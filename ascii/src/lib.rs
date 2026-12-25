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
//! against the printer definitions, which this crate reads from `PRINTER`.
//!
//! Canonical ASCII writes each command as its atoms separated by single
//! spaces, followed by a line feed. Nothing else is allowed: no comments, no
//! other whitespace, no leading zeros, and `e` only on its own.

mod decimal;
mod print;
pub mod symbols;

use bloop::{Case, Command, Eqn, Fact, Result, Step, Term};
pub use print::print;

/// The Bloop printer that defines canonical ASCII, in canonical ASCII:
/// `lib/decimal.bloop`, then `printer.bloop`, which the build script
/// generates (see `build/printer.rs`). See `lib/printer.md`.
pub const PRINTER: &str = concat!(
    include_str!("../lib/decimal.bloop"),
    include_str!(concat!(env!("OUT_DIR"), "/printer.bloop"))
);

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
    let mut certificate = parse(PRINTER)?;
    certificate.push(Command::Rewrite(Fact::Term(print(&program)), vec![Step::B], None));
    certificate.push(Command::Qed(Eqn::Thm(0), print(&program), printed));
    Ok(bloop::encode(&certificate))
}

/// Text as bits: each byte, least significant bit first.
fn text_bits(text: &[u8]) -> impl Iterator<Item = bool> + '_ {
    text.iter().flat_map(|&byte| (0..8).map(move |i| byte >> i & 1 == 1))
}

/// Parses canonical ASCII, rejecting any text that isn't exactly what `print` would produce.
pub fn parse(text: &str) -> Result<Vec<Command>> {
    let Some(body) = text.strip_suffix('\n') else {
        return if text.is_empty() {
            Ok(Vec::new())
        } else {
            Err("a program ends with a line feed".into())
        };
    };
    body.split('\n')
        .enumerate()
        .map(|(i, line)| Line::parse(line).map_err(|e| format!("line {}: {e}", i + 1)))
        .collect()
}

// Parsing.

/// The atoms of one line, which holds exactly one command.
struct Line<'a> {
    atoms: std::iter::Peekable<std::str::Split<'a, char>>,
}

/// A canonical decimal number: digits with no leading zeros. Canonical ASCII
/// puts no bound on numbers, but this implementation, like the checker,
/// represents them as `u32`.
fn parse_number(s: &str) -> Result<u32> {
    let canonical = !s.is_empty()
        && s.bytes().all(|b| b.is_ascii_digit())
        && (s == "0" || !s.starts_with('0'));
    if !canonical {
        return Err(format!("{s:?} is not a canonical number"));
    }
    s.parse::<u32>()
        .map_err(|_| format!("{s} is too large for this implementation"))
}

impl<'a> Line<'a> {
    fn parse(line: &'a str) -> Result<Command> {
        let mut line = Line {
            atoms: line.split(' ').peekable(),
        };
        let cmd = line.command()?;
        match line.atoms.next() {
            None => Ok(cmd),
            Some(atom) => Err(format!("unexpected {atom:?} after the command")),
        }
    }

    fn next(&mut self) -> Result<&'a str> {
        match self.atoms.next() {
            None => Err("the command ends too soon".into()),
            Some("") => Err("atoms are separated by exactly one space".into()),
            Some(atom) => Ok(atom),
        }
    }

    fn command(&mut self) -> Result<Command> {
        Ok(match self.next()? {
            "define" => Command::Define([self.term()?, self.term()?, self.term()?]),
            "rewrite" => {
                let fact = self.fact()?;
                let path = parse_path(self.next()?)?;
                let eqn = match self.atoms.peek() {
                    None => None,
                    Some(_) => Some(parse_eqn(self.next()?)?),
                };
                Command::Rewrite(fact, path, eqn)
            }
            "induct" => {
                let f = self.next()?;
                let f = parse_number(f.strip_prefix('f').ok_or("induct names a function")?)?;
                let (p, t) = (self.term()?, self.term()?);
                Command::Induct(f, p, t, [self.fact()?, self.fact()?, self.fact()?])
            }
            "qed" => Command::Qed(parse_eqn(self.next()?)?, self.term()?, self.term()?),
            other => return Err(format!("{other:?} is not a command")),
        })
    }

    fn fact(&mut self) -> Result<Fact> {
        let atom = self.next()?;
        if atom.starts_with('t') || atom.contains('@') {
            Ok(Fact::Eqn(parse_eqn(atom)?))
        } else {
            self.term_from(atom).map(Fact::Term)
        }
    }

    fn term(&mut self) -> Result<Term> {
        let atom = self.next()?;
        self.term_from(atom)
    }

    /// A term starting with `atom`: `e`, bits, or optional bits and a dot
    /// followed by a variable or a call, whose arguments are the next atoms.
    fn term_from(&mut self, atom: &'a str) -> Result<Term> {
        let is_bits = |s: &str| !s.is_empty() && s.bytes().all(|b| b == b'0' || b == b'1');
        let (bits, name) = match atom.split_once('.') {
            Some((bits, name)) if is_bits(bits) => (bits, Some(name)),
            Some(_) => return Err(format!("{atom:?} has a dot without bits before it")),
            None if atom == "e" => ("", None),
            None if is_bits(atom) => (atom, None),
            None => ("", Some(atom)),
        };
        let rest = match name {
            None => Term::e(),
            Some(name) => {
                if let Some(n) = name.strip_prefix('v') {
                    Term::var(parse_number(n)?)
                } else if let Some(n) = name.strip_prefix('f') {
                    let f = parse_number(n)?;
                    let a = self.term()?;
                    Term::call(f, a, self.term()?)
                } else {
                    return Err(format!("{atom:?} is not a term"));
                }
            }
        };
        Ok(rest.after(bits.bytes().map(|b| b == b'1')))
    }
}

fn parse_eqn(atom: &str) -> Result<Eqn> {
    if let Some(n) = atom.strip_prefix('t') {
        return Ok(Eqn::Thm(parse_number(n)?));
    }
    let (f, case) = atom
        .strip_prefix('f')
        .and_then(|rest| rest.split_once('@'))
        .ok_or_else(|| format!("{atom:?} is not an equation"))?;
    let case = match case {
        "e" => Case::E,
        "0" => Case::Zero,
        "1" => Case::One,
        _ => return Err(format!("{atom:?} has no such case")),
    };
    Ok(Eqn::Fn(parse_number(f)?, case))
}

fn parse_path(atom: &str) -> Result<Vec<Step>> {
    atom.chars()
        .map(|c| match c {
            'S' => Ok(Step::S),
            'A' => Ok(Step::A),
            'B' => Ok(Step::B),
            _ => Err(format!("{atom:?} is not a path")),
        })
        .collect()
}
