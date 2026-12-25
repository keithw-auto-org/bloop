//! Canonical ASCII: the Bloop printer that defines it, and a reference
//! printer and parser in Rust.
//!
//! Canonical ASCII is defined by a printer written in Bloop, `PRINTER`: a
//! text is the canonical form of a program exactly when it contains no NUL
//! and the Bloop printer prints the program as that text. Any
//! parser, such as the one here, finds a candidate program, and `certify`
//! confirms it with a Bloop proof, checked by the Bloop checker.
//!
//! The Rust printer serves as a test oracle. The candidate parse is checked
//! against the definitions in `PACKED_PRINTER`.
//!
//! Canonical ASCII writes each command as its atoms separated by single
//! spaces, followed by a line feed. Nothing else is allowed: no comments, no
//! other whitespace, no leading zeros, and `e` only on its own.

mod decimal;
mod parse;
mod print;
pub mod symbols;

use bloop::{Checker, Command, Eqn, Fact, Result, Step, Term};
pub use parse::parse;
pub use print::print;

/// The Bloop printer that defines canonical ASCII, in canonical ASCII:
/// `lib/decimal.bloop`, then `printer.bloop`, which the build script
/// generates (see `build/printer.rs`). See `lib/printer.md`.
pub const PRINTER: &str = concat!(
    include_str!("../lib/decimal.bloop"),
    include_str!(concat!(env!("OUT_DIR"), "/printer.bloop"))
);

/// The same complete program, including the decimal library and storage padding.
pub const PACKED_PRINTER: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/printer.bin"));

/// Read the fixed definitions without using the ASCII parser at verification time.
pub fn printer_definitions() -> Vec<Command> {
    let bits = bloop::unpad(PACKED_PRINTER).expect("generated printer padding");
    bloop::decode(&bits).expect("generated printer definitions")
}

/// The functions that `PRINTER` defines, by number. `lib/decimal.md` and
/// `lib/printer.md` describe each one.
pub mod functions {
    pub use crate::decimal::*;
    include!(concat!(env!("OUT_DIR"), "/functions.rs"));
}

/// The printer's main function: `print x e` is the canonical text of the program x.
pub use functions::PRINT;

/// Parses canonical ASCII and certifies the result. The reference parser
/// finds a program; then the Bloop checker checks a proof that the Bloop
/// printer prints that program as exactly `text`.
pub fn certify(text: &str) -> Result<Vec<Command>> {
    if text.as_bytes().contains(&0) {
        return Err("canonical ASCII contains no NUL".into());
    }
    let commands = parse(text)?;
    check_printed(&bloop::encode(&commands), text.as_bytes())?;
    Ok(commands)
}

/// Checks a program given in canonical ASCII: certifies the parse, then
/// checks the program.
pub fn check(text: &str) -> Result<()> {
    bloop::check_bits(&bloop::encode(&certify(text)?))
}

/// The canonical ASCII text of a program, given as its bits, from the Bloop
/// printer: the checker normalizes a call of it. Fails if the bits aren't a
/// well-formed program.
pub fn spell(program: &[bool]) -> Result<String> {
    let text = run_printer(program);
    if text.contains(&0) {
        let why = bloop::decode(program).err().unwrap_or("the printer rejects it".into());
        return Err(format!("not a well-formed program: {why}"));
    }
    String::from_utf8(text).map_err(|_| "the printer printed something other than ASCII".into())
}

/// What the Bloop printer prints for these bits, which need not be a
/// well-formed program.
fn run_printer(program: &[bool]) -> Vec<u8> {
    let mut checker = Checker::default();
    for cmd in printer_definitions() {
        checker.run(&cmd).expect("the printer's definitions are valid");
    }
    let print = Term::call(PRINT, Term::literal(program.to_vec()), Term::e());
    let normalize = Command::Rewrite(Fact::Term(print), vec![Step::B], None);
    checker.run(&normalize).expect("a term can always be normalized");
    let (_, text) = checker.statement(Eqn::Thm(0)).expect("it is the first theorem");
    let byte = |bits: &[bool]| bits.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b));
    text.bits.chunks(8).map(byte).collect()
}

/// Checks that the Bloop printer prints the bits of `program`, which need
/// not be a well-formed program, as exactly `text`.
pub fn check_printed(program: &[bool], text: &[u8]) -> Result<()> {
    bloop::check_bits(&certificate(program, text)?)
}

/// The Bloop program that `check_printed` checks: the printer, then a
/// normalizing rewrite of `print program e` and a `qed` confirming the text.
pub fn certificate(program: &[bool], text: &[u8]) -> Result<Vec<bool>> {
    let program = Term::literal(program.to_vec());
    let printed = Term::literal(text_bits(text).collect());
    let print = |x: &Term| Term::call(PRINT, x.clone(), Term::e());
    let mut certificate = printer_definitions();
    certificate.push(Command::Rewrite(Fact::Term(print(&program)), vec![Step::B], None));
    certificate.push(Command::Qed(Eqn::Thm(0), print(&program), printed));
    Ok(bloop::encode(&certificate))
}

/// Text as bits: each byte, least significant bit first.
fn text_bits(text: &[u8]) -> impl Iterator<Item = bool> + '_ {
    text.iter().flat_map(|&byte| (0..8).map(move |i| byte >> i & 1 == 1))
}
