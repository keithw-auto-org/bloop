//! Which command is the last to cite a theorem, so that the checker can forget it then.
//!
//! This isn't proved to be right, and doesn't have to be. The checker only forgets what
//! this says, and a command that cites something forgotten fails.

use crate::decode::Source;
use crate::Command;

/// The number of a command, for what isn't forgotten. There can be more commands than
/// numbers, and what this many cite is just kept.
const NEVER: u32 = u32::MAX;

/// For each theorem, the last command that cites it, or the one that makes it if none
/// does.
#[derive(Default)]
struct Uses {
    last: Vec<u32>,
    command: u32,
}

impl Uses {
    fn cite(&mut self, theorem: u32) {
        // Citing a theorem that doesn't exist yet is an error, found later.
        if let Some(last) = self.last.get_mut(theorem as usize) {
            *last = self.command;
        }
    }

    fn end(&mut self, makes_theorem: bool) {
        if makes_theorem {
            self.last.push(self.command);
        }
        self.command = self.command.saturating_add(1);
    }
}

pub fn last_uses(commands: &[Command]) -> Vec<u32> {
    let mut uses = Uses::default();
    for command in commands {
        command.theorems().for_each(|n| uses.cite(n));
        uses.end(command.makes_theorem());
    }
    uses.last.shrink_to_fit();
    uses.last
}

/// The same for a program in a file, without decoding it. If it isn't one, this stops
/// where that shows.
pub fn last_uses_in<S: Source>(bits: S) -> Vec<u32> {
    let mut uses = Uses::default();
    let mut skim = Skim { bits, pos: 0 };
    while skim.command(&mut uses).is_some() {}
    uses.last.shrink_to_fit();
    uses.last
}

/// The theorems that no command after this one cites, of those that it cites or makes.
/// There are at most four.
pub fn no_longer_cited(
    command: &Command, number: usize, made: usize, last: &[u32],
) -> [Option<u32>; 4] {
    let made = command.makes_theorem().then_some(made as u32);
    let is_last = |n: &u32| {
        last.get(*n as usize).is_some_and(|&last| last != NEVER && last as usize == number)
    };
    let mut done = [None; 4];
    let theorems = command.theorems().chain(made).filter(is_last);
    done.iter_mut().zip(theorems).for_each(|(done, n)| *done = Some(n));
    done
}

/// Goes over a program, and only looks at which theorems it cites.
struct Skim<S: Source> {
    bits: S,
    pos: usize,
}

impl<S: Source> Skim<S> {
    fn bit(&mut self) -> Option<bool> {
        let bit = (self.pos < self.bits.len()).then(|| self.bits.at(self.pos));
        self.pos += 1;
        bit
    }

    fn index(&mut self) -> Option<u32> {
        let (mut n, mut worth) = (0, 1);
        while self.bit()? {
            n |= if self.bit()? { worth } else { 0 };
            worth = worth << 1;
        }
        Some(n)
    }

    fn terms(&mut self, mut count: usize) -> Option<()> {
        while count > 0 {
            match (self.bit()?, self.bit()?) {
                (false, false) => count -= 1,
                (false, true) => drop(self.bit()?),
                (true, call) => {
                    self.index()?;
                    count = if call { count + 1 } else { count - 1 };
                }
            }
        }
        Some(())
    }

    fn equation(&mut self, uses: &mut Uses) -> Option<()> {
        let is_theorem = self.bit()?;
        let n = self.index()?;
        if is_theorem {
            uses.cite(n);
        } else if self.bit()? {
            self.bit()?;
        }
        Some(())
    }

    fn fact(&mut self, uses: &mut Uses) -> Option<()> {
        if self.bit()? { self.equation(uses) } else { self.terms(1) }
    }

    fn command(&mut self, uses: &mut Uses) -> Option<()> {
        let kind = (self.bit()?, self.bit()?);
        match kind {
            (false, false) => self.terms(3)?,
            (false, true) => {
                self.fact(uses)?;
                while (self.bit()?, self.bit()?) != (false, false) {}
                if !self.bit()? {
                    self.equation(uses)?;
                }
            }
            (true, false) => {
                self.index()?;
                self.terms(2)?;
                for _ in 0..3 {
                    self.fact(uses)?;
                }
            }
            (true, true) => {
                self.equation(uses)?;
                self.terms(2)?;
            }
        }
        uses.end(matches!(kind, (false, true) | (true, false)));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Case, Eqn, Fact, Packed, Step, Term, encode, pack};

    #[test]
    fn a_file_is_read_the_same_as_a_list() {
        let e = Term::e;
        let thm = |n| Fact::Eqn(Eqn::Thm(n));
        let call = || Term::call(300, Term::literal(vec![true, false]), Term::var(70_000));
        let normalize = |fact| Command::Rewrite(fact, vec![Step::S, Step::A, Step::B], None);
        let program = [
            Command::Define([call(), call(), e()]),
            normalize(Fact::Term(call())),
            normalize(Fact::Eqn(Eqn::Fn(5, Case::One))),
            Command::Rewrite(thm(0), vec![Step::B], Some(Eqn::Fn(1, Case::E))),
            Command::Rewrite(thm(9), vec![Step::B], Some(Eqn::Thm(1))),
            Command::Induct(3, call(), e(), [thm(1), Fact::Term(call()), thm(3)]),
            Command::Qed(Eqn::Thm(1), call(), call()),
            normalize(Fact::Term(e())),
        ];
        let last = last_uses(&program);
        assert_eq!(last, [3, 6, 3, 5, 5, 7]);
        let bytes = pack(&encode(&program));
        assert_eq!(last_uses_in(Packed::new(&bytes).unwrap()), last);
        // What isn't a program doesn't matter, as long as this ends.
        for length in 1..bytes.len() {
            if let Ok(bits) = Packed::new(&bytes[..length]) {
                last_uses_in(bits);
            }
        }
        assert_eq!(no_longer_cited(&program[3], 3, 2, &last), [Some(0), Some(2), None, None]);
    }

    #[test]
    fn what_more_commands_cite_than_can_be_counted_is_kept() {
        // As if there had been almost 2^32 commands before these.
        let mut uses = Uses { last: Vec::new(), command: NEVER - 2 };
        uses.end(true);
        for _ in 0..5 {
            uses.cite(0);
            uses.end(true);
        }
        assert_eq!(uses.last, [NEVER, NEVER - 1, NEVER, NEVER, NEVER, NEVER]);
        let qed = Command::Qed(Eqn::Thm(0), Term::e(), Term::e());
        let after = (NEVER as usize).checked_add(1).unwrap_or(0);
        for number in [NEVER as usize - 1, NEVER as usize, after, 0] {
            assert_eq!(no_longer_cited(&qed, number, 6, &uses.last), [None; 4]);
        }
    }
}
