//! Encoding commands in the binary format: the inverse of `decode`.

use crate::{Case, Command, Eqn, Fact, Step, Tail, Term};

/// Encodes a program's commands as its bits.
///
/// Panics if a rewrite has an empty path, which no program does.
pub fn encode(commands: &[Command]) -> Vec<bool> {
    let mut w = Writer(Vec::new());
    commands.iter().for_each(|cmd| w.command(cmd));
    w.0
}

/// Stores a program's bits in bytes: the bits, a `1`, then zeros to the byte
/// boundary, with each byte filled from its least significant bit. The inverse of `unpad`.
pub fn pack(bits: &[bool]) -> Vec<u8> {
    let mut bytes = vec![0u8; bits.len() / 8 + 1];
    for (i, _) in bits.iter().enumerate().filter(|(_, b)| **b) {
        bytes[i / 8] |= 1 << (i % 8);
    }
    bytes[bits.len() / 8] |= 1 << (bits.len() % 8);
    bytes
}

struct Writer(Vec<bool>);

impl Writer {
    fn bits(&mut self, bits: &str) {
        self.0.extend(bits.bytes().map(|b| b == b'1'));
    }

    /// `(1 b)* 0`: binary, least significant bit first, with no trailing zero.
    fn index(&mut self, mut n: u32) {
        while n > 0 {
            self.bits(if n & 1 == 1 { "11" } else { "10" });
            n >>= 1;
        }
        self.bits("0");
    }

    fn command(&mut self, cmd: &Command) {
        match cmd {
            Command::Define(bodies) => {
                self.bits("00");
                bodies.iter().for_each(|t| self.term(t));
            }
            Command::Rewrite(fact, path, eqn) => {
                self.bits("01");
                self.fact(fact);
                assert!(!path.is_empty(), "a rewrite has an empty path");
                for step in path {
                    self.bits(match step {
                        Step::S => "01",
                        Step::A => "10",
                        Step::B => "11",
                    });
                }
                self.bits("00");
                match eqn {
                    Some(eqn) => {
                        self.bits("0");
                        self.eqn(*eqn);
                    }
                    None => self.bits("1"),
                }
            }
            Command::Induct(f, p, t, facts) => {
                self.bits("10");
                self.index(*f);
                self.term(p);
                self.term(t);
                facts.iter().for_each(|fact| self.fact(fact));
            }
            Command::Qed(eqn, lhs, rhs) => {
                self.bits("11");
                self.eqn(*eqn);
                self.term(lhs);
                self.term(rhs);
            }
        }
    }

    fn term(&mut self, t: &Term) {
        for t in t.atoms() {
            for &b in &t.bits {
                self.bits(if b { "011" } else { "010" });
            }
            match &t.tail {
                Tail::E => self.bits("00"),
                Tail::Var(x) => {
                    self.bits("10");
                    self.index(*x);
                }
                Tail::Call(f, ..) => {
                    self.bits("11");
                    self.index(*f);
                }
            }
        }
    }

    fn fact(&mut self, fact: &Fact) {
        match fact {
            Fact::Term(t) => {
                self.bits("0");
                self.term(t);
            }
            Fact::Eqn(eqn) => {
                self.bits("1");
                self.eqn(*eqn);
            }
        }
    }

    fn eqn(&mut self, eqn: Eqn) {
        match eqn {
            Eqn::Fn(f, case) => {
                self.bits("0");
                self.index(f);
                self.bits(match case {
                    Case::E => "0",
                    Case::Zero => "10",
                    Case::One => "11",
                });
            }
            Eqn::Thm(n) => {
                self.bits("1");
                self.index(n);
            }
        }
    }
}
