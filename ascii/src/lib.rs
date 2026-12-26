//! Canonical ASCII: the Bloop printer that defines it, and a parser in Rust.
//!
//! Canonical ASCII is defined by a printer written in Bloop, `PRINTER`: a
//! text is the canonical form of a program exactly when it contains no NUL
//! and the Bloop printer prints the program as that text. Any
//! parser, such as the one here, finds a candidate program, and `certify`
//! confirms it by running the Bloop printer in the checker.
//!
//! The Bloop printer is the only printer here. All text comes from it, even
//! its own: the build has it print its own definitions. The tests check it and
//! the parser against each other, and against examples of each kind of atom.
//!
//! Canonical ASCII writes each command as its atoms separated by single
//! spaces, followed by a line feed. Nothing else is allowed: no comments, no
//! other whitespace, no leading zeros, and `e` only on its own.

mod decimal;
mod parse;
mod printer;
pub mod symbols;

use bloop::{Command, Eqn, Fact, Result, Step, Term};
pub use parse::parse;
use printer::Printer;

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

/// Parses canonical ASCII and certifies the result. The parser
/// finds a program; then the Bloop printer, run by the checker, has to print
/// each of its commands as exactly that line of `text`.
pub fn certify(text: &str) -> Result<Vec<Command>> {
    if text.as_bytes().contains(&0) {
        return Err("canonical ASCII contains no NUL".into());
    }
    let commands = parse(text)?;
    check_proposal(&commands, text.as_bytes())?;
    Ok(commands)
}

/// Checks that the printer prints these commands as exactly `text`.
fn check_proposal(commands: &[Command], text: &[u8]) -> Result<()> {
    let mut printer = Printer::new(printer_definitions(), PRINT);
    // By the joining theorem, each command's text comes next.
    let mut rest = text;
    for (i, cmd) in commands.iter().enumerate() {
        let printed = printer.print(&bloop::encode(std::slice::from_ref(cmd)));
        let after = rest.strip_prefix(&printed[..]);
        rest = after.ok_or_else(|| format!("line {}: the parser misread it", i + 1))?;
    }
    if !rest.is_empty() {
        return Err("the parser missed the end".into());
    }
    Ok(())
}

/// Checks a program given in canonical ASCII: certifies the parse, then
/// checks the program.
pub fn check(text: &str) -> Result<()> {
    bloop::check_commands(certify(text)?)
}

/// The canonical ASCII text of a program, given as its bits, from the Bloop
/// printer. Fails if the bits aren't a well-formed program.
pub fn spell(program: &[bool]) -> Result<String> {
    let mut printer = Printer::new(printer_definitions(), PRINT);
    let (mut text, mut rest, mut error) = (Vec::new(), program, None);
    while !rest.is_empty() {
        // If what is left can't be decoded, print it all. It may still be
        // well-formed, with a number that is too large for the checker.
        let (command, after) = bloop::split_first(rest).unwrap_or_else(|e| {
            error = Some(e);
            (rest, &[])
        });
        text.extend(printer.print(command));
        rest = after;
    }
    if text.contains(&0) {
        let why = error.unwrap_or("the printer rejects it".into());
        return Err(format!("not a well-formed program: {why}"));
    }
    String::from_utf8(text).map_err(|_| "the printer printed something other than ASCII".into())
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_proposal_has_to_account_for_all_of_the_text() {
        let line = "define e e e\n";
        let text = line.repeat(2);
        let commands = parse(&text).unwrap();
        assert!(check_proposal(&commands, text.as_bytes()).is_ok());
        assert!(check_proposal(&commands[..1], text.as_bytes()).is_err());
        assert!(check_proposal(&commands, line.as_bytes()).is_err());
        assert!(check_proposal(&[], line.as_bytes()).is_err());
    }
}
