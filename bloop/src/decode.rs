//! Decoding the binary format: a prefix code read in one left-to-right pass.

use crate::{Atom, Case, Command, Eqn, Fact, Head, Result, Step, Term};

/// Strips the storage padding (a `1`, then zeros to the byte boundary) and
/// returns the program's bits.
///
/// Bits are read least significant first, so bit `i` of the program is bit
/// `i % 8` of byte `i / 8`. Read as one little-endian integer, the file is
/// then the program's bits as a Bloop numeral, followed by a final 1 bit as the end marker.
pub fn unpad(bytes: &[u8]) -> Result<Vec<bool>> {
    let mut bits: Vec<bool> = bytes
        .iter()
        .flat_map(|&byte| (0..8).map(move |i| byte >> i & 1 == 1))
        .collect();
    match bits.iter().rposition(|&b| b) {
        Some(end) if bits.len() - end <= 8 => {
            bits.truncate(end);
            Ok(bits)
        }
        _ => Err("missing or misplaced end-of-program marker".into()),
    }
}

/// Decodes a whole program into its commands.
pub fn decode(bits: &[bool]) -> Result<Vec<Command>> {
    let mut r = Reader { bits };
    let mut commands = Vec::new();
    while !r.bits.is_empty() {
        commands.push(r.command()?);
    }
    Ok(commands)
}

/// The original bits of successive commands, without storage padding.
/// Stop after the first error. At most one decoded command is held at a time.
pub fn command_bits(bits: &[bool]) -> impl Iterator<Item = Result<&[bool]>> {
    let mut r = Reader { bits };
    std::iter::from_fn(move || {
        let before = r.bits;
        if before.is_empty() {
            return None;
        }
        Some(match r.command() {
            Ok(_) => Ok(&before[..before.len() - r.bits.len()]),
            Err(e) => {
                r.bits = &[];
                Err(e)
            }
        })
    })
}

struct Reader<'a> {
    bits: &'a [bool],
}

#[cold]
fn truncated() -> String {
    "program ends partway through a command".into()
}

impl Reader<'_> {
    #[inline]
    fn bit(&mut self) -> Result<bool> {
        let Some((&b, rest)) = self.bits.split_first() else { return Err(truncated()) };
        self.bits = rest;
        Ok(b)
    }

    #[inline]
    fn tag(&mut self) -> Result<(bool, bool)> {
        let [a, b, rest @ ..] = self.bits else { return Err(truncated()) };
        self.bits = rest;
        Ok((*a, *b))
    }

    /// `(1 b)* 0`: a binary numeral, least significant bit first, with no trailing zero.
    fn index(&mut self) -> Result<u32> {
        let (mut n, mut width, mut last) = (0u32, 0, true);
        while self.bit()? {
            if width == u32::BITS {
                return Err("index too large".into());
            }
            last = self.bit()?;
            n |= u32::from(last) << width;
            width += 1;
        }
        if last {
            Ok(n)
        } else {
            Err("index has a trailing zero".into())
        }
    }

    fn command(&mut self) -> Result<Command> {
        Ok(match self.tag()? {
            (false, false) => Command::Define([self.term()?, self.term()?, self.term()?]),
            (false, true) => Command::Rewrite(self.fact()?, self.path()?, self.just()?),
            (true, false) => Command::Induct(
                self.index()?,
                self.term()?,
                self.term()?,
                [self.fact()?, self.fact()?, self.fact()?],
            ),
            (true, true) => Command::Qed(self.eqn()?, self.term()?, self.term()?),
        })
    }

    fn term(&mut self) -> Result<Term> {
        Term::read(|| self.atom())
    }

    /// An atom of a term: leading bits (`01 b` each), then `e`, a variable, or
    /// a function.
    fn atom(&mut self) -> Result<Atom> {
        let mut bits = Vec::new();
        while let [false, true, b, rest @ ..] = self.bits {
            bits.push(*b);
            self.bits = rest;
        }
        let head = match self.tag()? {
            (false, false) => Head::E,
            (false, true) => return Err(truncated()), // 01 without its bit
            (true, false) => Head::Var(self.index()?),
            (true, true) => Head::Call(self.index()?),
        };
        Ok(Atom { bits, head })
    }

    fn fact(&mut self) -> Result<Fact> {
        Ok(if self.bit()? {
            Fact::Eqn(self.eqn()?)
        } else {
            Fact::Term(self.term()?)
        })
    }

    /// An equation to rewrite by, or `None` to normalize.
    fn just(&mut self) -> Result<Option<Eqn>> {
        Ok(if self.bit()? { None } else { Some(self.eqn()?) })
    }

    fn eqn(&mut self) -> Result<Eqn> {
        if self.bit()? {
            return Ok(Eqn::Thm(self.index()?));
        }
        let f = self.index()?;
        let case = match self.bit()? {
            false => Case::E,
            true if self.bit()? => Case::One,
            true => Case::Zero,
        };
        Ok(Eqn::Fn(f, case))
    }

    /// One or more letters, then `00`.
    fn path(&mut self) -> Result<Vec<Step>> {
        let mut path = Vec::new();
        loop {
            path.push(match self.tag()? {
                (false, false) if path.is_empty() => return Err("empty path".into()),
                (false, false) => return Ok(path),
                (false, true) => Step::S,
                (true, false) => Step::A,
                (true, true) => Step::B,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(s: &str) -> Vec<bool> {
        s.chars()
            .filter(|c| !c.is_whitespace())
            .map(|c| c == '1')
            .collect()
    }

    fn index(s: &str) -> Result<u32> {
        let bits = bits(s);
        let mut r = Reader { bits: &bits };
        let n = r.index()?;
        assert!(r.bits.is_empty(), "index must use every bit");
        Ok(n)
    }

    /// The numeral table in “Binary format”, with each numeral bit preceded by `1`.
    #[test]
    fn numerals() {
        let codes = [
            "0",
            "11 0",
            "10 11 0",
            "11 11 0",
            "10 10 11 0",
            "11 10 11 0",
            "10 11 11 0",
            "11 11 11 0",
        ];
        for (n, code) in codes.iter().enumerate() {
            assert_eq!(index(code), Ok(n as u32));
        }
    }

    #[test]
    fn trailing_zero_index_is_rejected() {
        assert!(index("10 0").is_err());
        assert!(index("11 10 0").is_err());
    }

    #[test]
    fn padding() {
        // Byte literals are written most significant bit first, so they read backwards.
        assert_eq!(unpad(&[0b0000_0001]), Ok(vec![]));
        assert_eq!(unpad(&[0b0001_0110]), Ok(bits("0110")));
        assert_eq!(unpad(&[0b1000_0000]), Ok(bits("0000000")));
        assert_eq!(unpad(&[0b1111_1111, 0b0000_0010]), Ok(bits("11111111 0")));
        assert!(unpad(&[]).is_err());
        assert!(
            unpad(&[0b0000_0001, 0]).is_err(),
            "padding longer than a byte"
        );
    }

    #[test]
    fn empty_path_is_rejected() {
        // `rewrite e B`, then the same without the B.
        let one_letter = [Command::Rewrite(Fact::Term(Term::e()), vec![Step::B], None)];
        assert_eq!(decode(&bits("01 0 00 11 00 1")).as_deref(), Ok(&one_letter[..]));
        assert_eq!(decode(&bits("01 0 00 00 1")), Err("empty path".into()));
    }

    #[test]
    fn truncated_program_is_rejected() {
        assert!(decode(&bits("00 00 00")).is_err());
        assert!(decode(&bits("0")).is_err());
        // Truncate a literal at either half of its tag, or before its bit.
        for tail in ["", "0", "01", "01 1", "01 1 01"] {
            let input = bits(&format!("00 00 00 {tail}"));
            assert_eq!(decode(&input), Err(truncated()));
        }
    }
}
