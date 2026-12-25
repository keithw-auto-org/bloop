//! Reference parser. The build also uses it to read the decimal library.

use bloop::{Atom, Case, Command, Eqn, Fact, Head, Result, Step, Term};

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
        let is_eqn = |atom: &&str| atom.starts_with('t') || atom.contains('@');
        match self.atoms.next_if(is_eqn) {
            Some(atom) => parse_eqn(atom).map(Fact::Eqn),
            None => self.term().map(Fact::Term),
        }
    }

    fn term(&mut self) -> Result<Term> {
        Term::read(|| parse_term_atom(self.next()?))
    }
}

/// An atom of a term: `e`, bits, or optional bits and a dot followed by a
/// variable or a function.
fn parse_term_atom(atom: &str) -> Result<Atom> {
    let is_bits = |s: &str| !s.is_empty() && s.bytes().all(|b| b == b'0' || b == b'1');
    let (bits, name) = match atom.split_once('.') {
        Some((bits, name)) if is_bits(bits) => (bits, Some(name)),
        Some(_) => return Err(format!("{atom:?} has a dot without bits before it")),
        None if atom == "e" => ("", None),
        None if is_bits(atom) => (atom, None),
        None => ("", Some(atom)),
    };
    let head = match name.map(|name| name.split_at_checked(1)) {
        None => Head::E,
        Some(Some(("v", n))) => Head::Var(parse_number(n)?),
        Some(Some(("f", n))) => Head::Call(parse_number(n)?),
        Some(_) => return Err(format!("{atom:?} is not a term")),
    };
    Ok(Atom { bits: bits.bytes().map(|b| b == b'1').collect(), head })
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
