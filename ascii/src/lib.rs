//! Canonical ASCII, the first layer on Bloop: its programs, as text.
//!
//! What a layer is made of is in `bloop/src/layer.rs`. This one is as simple
//! as they get. Its programs are Bloop programs, and a text is one exactly as
//! the printer prints it. So `tokenize`, `lower`, `canonicalize` and `lift` do nothing,
//! and what defines this layer is the printer. `lib/printer.md` explains that, and
//! `lib/parser.md` the parser.
//!
//! The functions are written in Bloop, and the build script generates them. The code
//! here only runs them.
//!
//! Canonical ASCII writes each command as its atoms separated by single
//! spaces, followed by a line feed. Nothing else is allowed: no comments, no
//! other whitespace, no leading zeros, and `e` only on its own.

mod decimal;
mod run;
pub mod symbols;

use bloop::{Command, Eqn, Fact, Layer, Result, Runner, SAME, Step, Term, WELL_FORMED, Wrong};
use functions::{ASCII_PARSE, ASCII_PRINT};
use run::{bits_text, text_bits};

/// The Bloop printer that defines canonical ASCII, in canonical ASCII. The
/// build script generates it, and has it print itself.
pub const PRINTER: &str = include_str!(concat!(env!("OUT_DIR"), "/printer.bloop"));

/// The same program, in the binary format.
pub const PACKED_PRINTER: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/printer.bin"));

/// The printer, and then the layer's other functions, in the binary format.
const PACKED_LAYER: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/layer.bin"));

fn unpack(packed: &[u8]) -> Vec<Command> {
    bloop::decode_bytes(packed).expect("the generated definitions are well-formed")
}

/// The definitions of the printer.
pub fn printer_definitions() -> Vec<Command> {
    unpack(PACKED_PRINTER)
}

/// The definitions of all the layer's functions. The printer's come first.
pub fn definitions() -> Vec<Command> {
    unpack(PACKED_LAYER)
}

/// Which of those are the layer's functions.
pub const LAYER: Layer = Layer {
    tokenize: SAME,
    print: ASCII_PRINT,
    parse: ASCII_PARSE,
    well_formed: WELL_FORMED,
    lower: SAME,
    canonicalize: SAME,
    lift: SAME,
};

/// The functions that these define, by number. The documents in `lib` describe
/// each one.
pub mod functions {
    pub use crate::decimal::*;
    pub use bloop::SAME;
    include!(concat!(env!("OUT_DIR"), "/functions.rs"));
}

/// The program that a text is for.
///
/// This parses one line at a time, since working out all of a long text at once takes
/// much more memory. Nothing is promised about that. For a proof, it doesn't matter,
/// since that is checked. `verify` reads what a person sees all at once.
pub fn parse(text: &str) -> Result<Vec<Command>> {
    let mut bloop = Runner::new(&definitions())?;
    let mut program = Vec::new();
    for (i, line) in text.split_inclusive('\n').enumerate() {
        let guess = bloop.call(ASCII_PARSE, text_bits(line.as_bytes()))?;
        let printed = bits_text(&bloop.call(ASCII_PRINT, guess.clone())?);
        if printed != line.as_bytes() {
            return Err(format!("line {}: not canonical ASCII{}", i + 1, hint(line, printed)));
        }
        program.extend(bloop::decode(&guess)?);
    }
    Ok(program)
}

/// What a line that isn't canonical may have been meant to be, for an error
/// message: the parser's guess, if it's any program at all.
fn hint(line: &str, printed: Vec<u8>) -> String {
    if !line.ends_with('\n') {
        return ", which needs a line feed at its end".into();
    }
    match String::from_utf8(printed) {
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

/// What a program defines and states, without its proof: the same `define`s and
/// `qed`s, where each `qed` cites t0 instead of the theorem that states it. That is
/// for people to read, and doesn't matter for whether something is accepted.
pub fn claims(program: &[Command]) -> Vec<Command> {
    let claim = |command: &Command| match command {
        Command::Define(_) => Some(command.clone()),
        Command::Qed(_, l, r) => Some(Command::Qed(Eqn::Thm(0), l.clone(), r.clone())),
        Command::Rewrite(..) | Command::Induct(..) => None,
    };
    program.iter().filter_map(claim).collect()
}

/// Checks that `proof` proves everything that `text` states, and gives the number of
/// statements.
///
/// If this accepts them, the text is what the printer prints for some program, and
/// everything that this program states is true. That there is only one such program
/// has to be proved in Bloop, and this doesn't check that: `ProvedLayer` does.
pub fn verify(text: &str, proof: Vec<Command>) -> Result<usize> {
    let mut bloop = Runner::new(&definitions())?;
    let read = bloop::read_text(&mut bloop, LAYER, text.as_bytes());
    let (_, program) = read.map_err(|wrong| explain(text, wrong))?;
    bloop::check_claims(&program, proof)?;
    Ok(count_statements(&program))
}

pub fn count_statements(program: &[Command]) -> usize {
    program.iter().filter(|command| matches!(command, Command::Qed(..))).count()
}

/// What is wrong with a text, for people. `read_text` only says that something is.
pub fn explain(text: &str, wrong: Wrong) -> String {
    match wrong {
        Wrong::Text => parse(text).err().unwrap_or_else(|| "not canonical ASCII".into()),
        Wrong::Lowered => "this stands for something that isn't a Bloop program".into(),
        Wrong::Other(why) => why,
    }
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
        text.extend(bits_text(&bloop.call(ASCII_PRINT, command.to_vec())?));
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
    bloop::check_bits(&print_proof(program, text)?)
}

/// The Bloop program that `check_printed` checks: the printer, then a
/// normalizing rewrite of `print program e` and a `qed` confirming the text.
pub fn print_proof(program: &[bool], text: &[u8]) -> Result<Vec<bool>> {
    let program = Term::literal(program.to_vec());
    let printed = Term::literal(text_bits(text));
    let print = |x: &Term| Term::call(ASCII_PRINT, x.clone(), Term::e());
    let mut proof = printer_definitions();
    proof.push(Command::Rewrite(Fact::Term(print(&program)), vec![Step::B], None));
    proof.push(Command::Qed(Eqn::Thm(0), print(&program), printed));
    Ok(bloop::encode(&proof))
}
