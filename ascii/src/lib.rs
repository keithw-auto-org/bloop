//! Canonical ASCII for Bloop programs, defined by a printer and read by a
//! parser, both written in Bloop.
//!
//! A text is the canonical form of a program exactly when it contains no NUL
//! and the printer prints the program as that text. The `proofs` crate proves
//! that the parser accepts all such texts, and that whatever it accepts is
//! printed as that text again. The code here only runs the two, in the Bloop
//! checker. `lib/printer.md` and `lib/parser.md` explain them.
//!
//! A third function in Bloop says what a program claims, without its proof.
//! `lib/meaning.md` explains that, and how a program is checked against claims.
//!
//! Canonical ASCII writes each command as its atoms separated by single
//! spaces, followed by a line feed. Nothing else is allowed: no comments, no
//! other whitespace, no leading zeros, and `e` only on its own.

mod decimal;
mod run;
pub mod symbols;

use bloop::{Command, Eqn, Fact, Result, Runner, Step, Term, Wrong};
use functions::{MEANING, PARSE, READ};
use run::{bits_text, text_bits};

/// The Bloop printer that defines canonical ASCII, in canonical ASCII. The
/// build script generates it, and has it print itself.
pub const PRINTER: &str = include_str!(concat!(env!("OUT_DIR"), "/printer.bloop"));

/// The same program, in the binary format.
pub const PACKED_PRINTER: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/printer.bin"));

/// The printer, and then the parser, in the binary format.
const PACKED_PARSER: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/parser.bin"));

/// The same, and then the function that says what a program claims.
const PACKED_MEANING: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/meaning.bin"));

fn unpack(packed: &[u8]) -> Vec<Command> {
    let bits = bloop::unpad(packed).expect("the generated definitions are padded");
    bloop::decode(&bits).expect("the generated definitions are well-formed")
}

/// The definitions of the printer.
pub fn printer_definitions() -> Vec<Command> {
    unpack(PACKED_PRINTER)
}

/// The definitions of the printer, and then the parser. What is proved about
/// those doesn't depend on any that come after.
pub fn parser_definitions() -> Vec<Command> {
    unpack(PACKED_PARSER)
}

/// The same, and then the function that says what a program claims.
pub fn meaning_definitions() -> Vec<Command> {
    unpack(PACKED_MEANING)
}

/// The functions that these define, by number. The documents in `lib` describe
/// each one.
pub mod functions {
    pub use crate::decimal::*;
    include!(concat!(env!("OUT_DIR"), "/functions.rs"));
}

/// The printer's main function: `print x e` is the canonical text of the program x.
pub use functions::PRINT;

/// Parses canonical ASCII.
///
/// This parses one line at a time. If each has the text of a program, all have
/// that of those programs together: that is proved too (see
/// `joining_statement` in the `proofs` crate, and `joins` in `bloop/src/layer.rs`).
pub fn parse(text: &str) -> Result<Vec<Command>> {
    let mut bloop = Runner::new(&parser_definitions())?;
    let (start, end) = before_long_atom(text);
    let read = bloop::read_source(&mut bloop, PARSE, None, start.as_bytes());
    let commands = read.map_err(|wrong| explain(&mut bloop, text, wrong))?;
    end.map_or(Ok(commands), Err)
}

/// What is wrong with a source, for people.
fn explain(bloop: &mut Runner, text: &str, wrong: Wrong) -> String {
    match wrong {
        Wrong::Line(i) => {
            let line = text.split_inclusive('\n').nth(i).unwrap_or_default();
            format!("line {}: not canonical ASCII{}", i + 1, hint(bloop, line))
        }
        Wrong::Other(why) => why,
    }
}

/// The lines before the first with an atom that is too long, and an error for
/// that one, if there is any.
///
/// The reader is careless, and would work out a number of any length, only for
/// it to be rejected. That can take very long.
fn before_long_atom(text: &str) -> (&str, Option<String>) {
    let mut start = 0;
    for (i, line) in text.split_inclusive('\n').enumerate() {
        if has_long_atom(line) {
            let why = format!("line {}: not canonical ASCII: an atom is too long", i + 1);
            return (&text[..start], Some(why));
        }
        start += line.len();
    }
    (text, None)
}

/// Whether a line has an atom that is longer than any in canonical ASCII can
/// be. Only bits and paths can have any length. After any bits, the longest
/// atoms are like `f4294967295@e`.
fn has_long_atom(line: &str) -> bool {
    line.trim_end_matches('\n').split(' ').any(|atom| {
        let rest = atom.trim_start_matches(['0', '1']);
        rest.len() > 13 && !rest.bytes().all(|b| matches!(b, b'A' | b'B' | b'S'))
    })
}

/// What a line that isn't canonical may have been meant to be, for an error
/// message. The reader that the parser uses is careless, and may have a guess.
fn hint(bloop: &mut Runner, line: &str) -> String {
    if !line.ends_with('\n') {
        return ", which needs a line feed at its end".into();
    }
    let guess = bloop.call(READ, text_bits(line.as_bytes())).unwrap_or_default();
    let text = bits_text(&bloop.call(PRINT, guess).unwrap_or_default());
    match String::from_utf8(text) {
        Ok(text) if !text.contains('\0') && !text.is_empty() => {
            format!(", but read as {:?}", text.trim_end())
        }
        _ => String::new(),
    }
}

/// Checks a program given in canonical ASCII.
pub fn check(text: &str) -> Result<()> {
    bloop::check_commands(parse(text)?)
}

/// What a program defines and claims, without its proof: the same `define`s and
/// `qed`s, where each `qed` cites t0 instead of the theorem that states it.
/// This runs the Bloop function that defines what canonical ASCII means, on one
/// command at a time. It's proved that this gives the same (see the `meaning`
/// module in the `proofs` crate).
pub fn claims(program: &[Command]) -> Result<Vec<Command>> {
    let mut bloop = Runner::new(&meaning_definitions())?;
    let mut claims = Vec::new();
    for command in program {
        let claim = bloop.call(MEANING, bloop::encode(std::slice::from_ref(command)))?;
        claims.extend(bloop::decode(&claim)?);
    }
    Ok(claims)
}

/// Checks that `program` proves what `source` claims, in canonical ASCII, and
/// gives the number of statements that it claims.
///
/// `bloop::verify_source` does all of it, and is proved to be right: if it
/// accepts the program, every claim is true, and the claims are what `MEANING`
/// gives for the program that `PARSE` gives for the source.
pub fn verify(source: &str, program: Vec<Command>) -> Result<usize> {
    let definitions = meaning_definitions();
    if let (_, Some(why)) = before_long_atom(source) {
        return Err(why);
    }
    let claims = bloop::verify_source(&definitions, PARSE, MEANING, source.as_bytes(), program);
    let claims = claims.or_else(|wrong| {
        Err(explain(&mut Runner::new(&definitions)?, source, wrong))
    })?;
    Ok(claims.iter().filter(|cmd| matches!(cmd, Command::Qed(..))).count())
}

/// The canonical ASCII text of a program, given as its bits. Fails if the bits
/// aren't a well-formed program.
///
/// This prints one command at a time, as `parse` reads them. Printing all of
/// them at once takes memory for every bit.
pub fn spell(program: &[bool]) -> Result<String> {
    let mut bloop = Runner::new(&printer_definitions())?;
    let malformed = |why: &str| format!("not a well-formed program: {why}");
    let (mut text, mut rest) = (Vec::new(), program);
    while !rest.is_empty() {
        let (command, after) = bloop::split_first(rest).map_err(|e| malformed(&e))?;
        text.extend(bits_text(&bloop.call(PRINT, command.to_vec())?));
        rest = after;
    }
    if text.contains(&0) {
        return Err(malformed("the printer rejects it"));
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
    let printed = Term::literal(text_bits(text));
    let print = |x: &Term| Term::call(PRINT, x.clone(), Term::e());
    let mut certificate = printer_definitions();
    certificate.push(Command::Rewrite(Fact::Term(print(&program)), vec![Step::B], None));
    certificate.push(Command::Qed(Eqn::Thm(0), print(&program), printed));
    Ok(bloop::encode(&certificate))
}
