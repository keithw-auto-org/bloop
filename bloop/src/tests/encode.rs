//! `encode` and `pack`, as the inverses of `decode` and `unpad`.

use super::to_bits;
use crate::{Case, Command, Eqn, Fact, Step, Term, decode, encode, pack, split_first, unpad};

#[test]
fn append_encodes_to_its_bits() {
    let bits = to_bits("00  10 110  01 0 11 0 10 0 10 110  01 1 11 0 10 0 10 110");
    assert_eq!(encode(&decode(&bits).unwrap()), bits);
}

#[test]
fn empty_program() {
    assert_eq!(encode(&[]), Vec::<bool>::new());
    assert_eq!(pack(&[]), vec![1]);
    assert_eq!(unpad(&pack(&[])).unwrap(), Vec::<bool>::new());
}

/// A small deterministic random generator (xorshift), so the tests need no dependencies.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// Mostly small numbers, occasionally large ones.
    fn index(&mut self) -> u32 {
        match self.below(10) {
            0 => self.next() as u32,
            1 => self.below(1000) as u32,
            _ => self.below(12) as u32,
        }
    }

    fn term(&mut self, depth: u32) -> Term {
        match self.below(if depth == 0 { 3 } else { 5 }) {
            0 => Term::e(),
            1 => Term::var(self.index()),
            2 | 3 => {
                let b = self.below(2) == 1;
                self.term(depth.saturating_sub(1)).after([b])
            }
            _ => Term::call(self.index(), self.term(depth - 1), self.term(depth - 1)),
        }
    }

    fn eqn(&mut self) -> Eqn {
        if self.below(2) == 0 {
            Eqn::Thm(self.index())
        } else {
            let case = [Case::E, Case::Zero, Case::One][self.below(3) as usize];
            Eqn::Fn(self.index(), case)
        }
    }

    fn fact(&mut self) -> Fact {
        if self.below(2) == 0 {
            Fact::Eqn(self.eqn())
        } else {
            Fact::Term(self.term(3))
        }
    }

    fn command(&mut self) -> Command {
        match self.below(4) {
            0 => Command::Define([self.term(4), self.term(4), self.term(4)]),
            1 => {
                let path = (0..1 + self.below(4))
                    .map(|_| [Step::S, Step::A, Step::B][self.below(3) as usize])
                    .collect();
                let eqn = (self.below(2) == 0).then(|| self.eqn());
                Command::Rewrite(self.fact(), path, eqn)
            }
            2 => Command::Induct(
                self.index(),
                self.term(3),
                self.term(3),
                [self.fact(), self.fact(), self.fact()],
            ),
            _ => Command::Qed(self.eqn(), self.term(4), self.term(4)),
        }
    }
}

#[test]
fn random_programs_round_trip() {
    let mut rng = Rng(0x5eed_b100);
    for _ in 0..2000 {
        let commands: Vec<Command> = (0..rng.below(6)).map(|_| rng.command()).collect();
        let bits = encode(&commands);
        assert_eq!(decode(&bits).unwrap(), commands);
        assert_eq!(unpad(&pack(&bits)).unwrap(), bits);
        // The first command's bits, and so on.
        let mut rest = &bits[..];
        for cmd in &commands {
            let (first, after) = split_first(rest).unwrap();
            assert_eq!(first, encode(&[cmd.clone()]));
            rest = after;
        }
        assert!(rest.is_empty() && split_first(rest).is_err());
    }
}
