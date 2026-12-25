//! Shared test helpers.

#![allow(dead_code)]

pub mod helper_printer;

use bloop::{Case, Command, Eqn, Fact, Step, Term};

/// A small deterministic random generator (xorshift), so the tests need no dependencies.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// Mostly small numbers, occasionally large ones.
    pub fn index(&mut self) -> u32 {
        match self.below(10) {
            0 => self.next() as u32,
            1 => self.below(1000) as u32,
            _ => self.below(12) as u32,
        }
    }

    pub fn term(&mut self, depth: u32) -> Term {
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

    pub fn eqn(&mut self) -> Eqn {
        if self.below(2) == 0 {
            Eqn::Thm(self.index())
        } else {
            let case = [Case::E, Case::Zero, Case::One][self.below(3) as usize];
            Eqn::Fn(self.index(), case)
        }
    }

    pub fn fact(&mut self) -> Fact {
        if self.below(2) == 0 {
            Fact::Eqn(self.eqn())
        } else {
            Fact::Term(self.term(3))
        }
    }

    pub fn command(&mut self) -> Command {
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

impl Rng {
    /// A random program of up to `n` commands.
    pub fn program(&mut self, n: u64) -> Vec<Command> {
        (0..self.below(n + 1)).map(|_| self.command()).collect()
    }
}
