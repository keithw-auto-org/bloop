//! Canonical ASCII: the Bloop printer that defines it, and a reference
//! printer and parser in Rust.
//!
//! Canonical ASCII is defined by a printer written in Bloop, `PRINTER`: a
//! text is the canonical form of a program exactly when the Bloop printer
//! prints that program as that text. Parsing needs no Bloop parser. Any
//! parser, such as the one here, finds a candidate program, and `certify`
//! confirms it with a Bloop proof, checked by the Bloop checker.
//!
//! So the Rust code here is not trusted. Its printer is the oracle that the
//! Bloop printer is tested against, and its parser is a convenience whose
//! answers `certify` checks.
//!
//! Canonical ASCII writes each command as its atoms separated by single
//! spaces, followed by a line feed. Nothing else is allowed: no comments, no
//! other whitespace, no leading zeros, and `e` only on its own.

use bloop::{Case, Command, Eqn, Fact, Result, Step, Term};
use std::rc::Rc;

/// The Bloop printer that defines canonical ASCII, in canonical ASCII:
/// `lib/decimal.bloop`, then `printer.bloop`, which the build script
/// generates (see `build/printer.rs`). See `lib/printer.md`.
pub const PRINTER: &str = concat!(
    include_str!("../lib/decimal.bloop"),
    include_str!(concat!(env!("OUT_DIR"), "/printer.bloop"))
);

/// The printer's main function: `f60 x e` is the canonical text of the program x.
pub const PRINT: u32 = 60;

/// Parses canonical ASCII and certifies the result. The reference parser
/// finds a program; then the Bloop checker checks a proof that the Bloop
/// printer prints that program as exactly `text`.
pub fn certify(text: &str) -> Result<Vec<Command>> {
    let commands = parse(text)?;
    check_printed(bloop::encode(&commands), text.as_bytes().to_vec())?;
    Ok(commands)
}

/// Checks a program given in canonical ASCII: certifies the parse, then
/// checks the program.
pub fn check(text: &str) -> Result<()> {
    let program = bloop::encode(&certify(text)?);
    on_large_stack(move || bloop::check_bits(&program))
}

/// Runs `f` on a thread with a large stack, since the checker's
/// normalization recurses once per bit of a long input.
fn on_large_stack(f: impl FnOnce() -> Result<()> + Send + 'static) -> Result<()> {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "the checker panicked".to_string())?
}

/// Checks that the Bloop printer prints the bits of `program`, which need
/// not be a well-formed program, as exactly `text`.
///
/// The check is a Bloop program: the printer, then a normalizing rewrite of
/// `f60 program e` and a `qed` confirming the text. Building, encoding, and
/// normalizing its literals recurse once per bit, so it runs on a large stack.
pub fn check_printed(program: Vec<bool>, text: Vec<u8>) -> Result<()> {
    on_large_stack(move || {
        let program = literal(&program);
        let printed = literal(&text_bits(&text));
        let call = |x: &Rc<Term>| call(PRINT, x.clone(), e());
        let mut certificate = parse(PRINTER)?;
        certificate.push(Command::Rewrite(Fact::Term(call(&program)), vec![Step::B], None));
        certificate.push(Command::Qed(Eqn::Thm(0), call(&program), printed));
        bloop::check_bits(&bloop::encode(&certificate))
    })
}

/// Bits as a Bloop literal.
fn literal(bits: &[bool]) -> Rc<Term> {
    bits.iter().rev().fold(e(), |t, &b| bit(b, t))
}

/// Text as bits: each byte, least significant bit first.
fn text_bits(text: &[u8]) -> Vec<bool> {
    text.iter().flat_map(|&byte| (0..8).map(move |i| byte >> i & 1 == 1)).collect()
}

fn e() -> Rc<Term> {
    Rc::new(Term::E)
}

fn bit(b: bool, t: Rc<Term>) -> Rc<Term> {
    Rc::new(Term::Bit(b, t))
}

fn var(x: u32) -> Rc<Term> {
    Rc::new(Term::Var(x))
}

fn call(f: u32, a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
    Rc::new(Term::Call(f, a, b))
}

/// Prints a program in canonical ASCII. Fails only for a program with an
/// empty rewrite path, which has no canonical form.
pub fn print(commands: &[Command]) -> Result<String> {
    let mut out = String::new();
    for cmd in commands {
        let mut atoms = Vec::new();
        command_atoms(cmd, &mut atoms)?;
        out.push_str(&atoms.join(" "));
        out.push('\n');
    }
    Ok(out)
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

// Printing.

fn command_atoms(cmd: &Command, atoms: &mut Vec<String>) -> Result<()> {
    match cmd {
        Command::Define(bodies) => {
            atoms.push("define".into());
            bodies.iter().try_for_each(|t| term_atoms(t, atoms))?;
        }
        Command::Rewrite(fact, path, eqn) => {
            atoms.push("rewrite".into());
            fact_atoms(fact, atoms)?;
            if path.is_empty() {
                return Err("an empty path has no canonical form".into());
            }
            atoms.push(path.iter().map(|step| step_letter(*step)).collect());
            if let Some(eqn) = eqn {
                atoms.push(eqn_atom(*eqn));
            }
        }
        Command::Induct(f, p, t, facts) => {
            atoms.push("induct".into());
            atoms.push(format!("f{f}"));
            term_atoms(p, atoms)?;
            term_atoms(t, atoms)?;
            facts.iter().try_for_each(|fact| fact_atoms(fact, atoms))?;
        }
        Command::Qed(eqn, lhs, rhs) => {
            atoms.push("qed".into());
            atoms.push(eqn_atom(*eqn));
            term_atoms(lhs, atoms)?;
            term_atoms(rhs, atoms)?;
        }
    }
    Ok(())
}

fn step_letter(step: Step) -> char {
    match step {
        Step::S => 'S',
        Step::A => 'A',
        Step::B => 'B',
    }
}

/// A term's atoms: leading bits are written together, followed by a dot
/// before a variable or call, or nothing before `e`.
fn term_atoms(t: &Term, atoms: &mut Vec<String>) -> Result<()> {
    let mut bits = String::new();
    let mut t = t;
    while let Term::Bit(b, rest) = t {
        bits.push(if *b { '1' } else { '0' });
        t = rest;
    }
    let dot = if bits.is_empty() { "" } else { "." };
    match t {
        Term::E if bits.is_empty() => atoms.push("e".into()),
        Term::E => atoms.push(bits),
        Term::Var(x) => atoms.push(format!("{bits}{dot}v{x}")),
        Term::Call(f, a, b) => {
            atoms.push(format!("{bits}{dot}f{f}"));
            term_atoms(a, atoms)?;
            term_atoms(b, atoms)?;
        }
        Term::Bit(..) => unreachable!("leading bits were consumed above"),
    }
    Ok(())
}

fn fact_atoms(fact: &Fact, atoms: &mut Vec<String>) -> Result<()> {
    match fact {
        Fact::Eqn(eqn) => atoms.push(eqn_atom(*eqn)),
        Fact::Term(t) => term_atoms(t, atoms)?,
    }
    Ok(())
}

fn eqn_atom(eqn: Eqn) -> String {
    match eqn {
        Eqn::Fn(f, case) => {
            let case = match case {
                Case::E => 'e',
                Case::Zero => '0',
                Case::One => '1',
            };
            format!("f{f}@{case}")
        }
        Eqn::Thm(n) => format!("t{n}"),
    }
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

    fn term(&mut self) -> Result<Rc<Term>> {
        let atom = self.next()?;
        self.term_from(atom)
    }

    /// A term starting with `atom`: `e`, bits, or optional bits and a dot
    /// followed by a variable or a call, whose arguments are the next atoms.
    fn term_from(&mut self, atom: &'a str) -> Result<Rc<Term>> {
        let is_bits = |s: &str| !s.is_empty() && s.bytes().all(|b| b == b'0' || b == b'1');
        let (bits, name) = match atom.split_once('.') {
            Some((bits, name)) if is_bits(bits) => (bits, Some(name)),
            Some(_) => return Err(format!("{atom:?} has a dot without bits before it")),
            None if atom == "e" => ("", None),
            None if is_bits(atom) => (atom, None),
            None => ("", Some(atom)),
        };
        let rest = match name {
            None => e(),
            Some(name) => {
                if let Some(n) = name.strip_prefix('v') {
                    var(parse_number(n)?)
                } else if let Some(n) = name.strip_prefix('f') {
                    let f = parse_number(n)?;
                    let a = self.term()?;
                    call(f, a, self.term()?)
                } else {
                    return Err(format!("{atom:?} is not a term"));
                }
            }
        };
        Ok(bits.bytes().rev().fold(rest, |t, b| bit(b == b'1', t)))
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
