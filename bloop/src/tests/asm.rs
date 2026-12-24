//! UNOFFICIAL test scaffolding: a rough assembler from ASCII to the binary
//! format, so that tests can quote the design doc's examples verbatim.
//!
//! This is *not* the canonical ASCII parser. That will be written in Bloop
//! itself, with a printer and proofs that the two invert each other and that
//! non-canonical text is rejected. This assembler accepts plenty of
//! non-canonical text (`;` comments, any whitespace, leading zeros in
//! numbers, `0.e`), panics on malformed input instead of rejecting it, and
//! has no printer. Don't build on it.

use crate::{Step, Term};
use std::rc::Rc;

/// Assembles a program into its bits.
pub fn program(src: &str) -> Vec<bool> {
    let tokens = src
        .lines()
        .flat_map(|line| line.split(';').next().unwrap().split_whitespace());
    let mut asm = Asm {
        tokens: tokens.collect::<Vec<_>>().into_iter().peekable(),
        out: String::new(),
    };
    while let Some(keyword) = asm.tokens.next() {
        asm.command(keyword);
    }
    to_bits(&asm.out)
}

/// Assembles a single term and decodes it back, for testing term operations.
pub fn term(src: &str) -> Rc<Term> {
    let bits = program(&format!("qed t0 {src} e"));
    match crate::decode(&bits).unwrap().remove(0) {
        crate::Command::Qed(_, t, _) => t,
        _ => unreachable!(),
    }
}

pub fn path(src: &str) -> Vec<Step> {
    src.chars()
        .map(|c| match c {
            'S' => Step::S,
            'A' => Step::A,
            'B' => Step::B,
            _ => panic!("bad path {src}"),
        })
        .collect()
}

pub fn to_bits(s: &str) -> Vec<bool> {
    s.chars()
        .filter(|c| !c.is_whitespace())
        .map(|c| c == '1')
        .collect()
}

struct Asm<'a> {
    tokens: std::iter::Peekable<std::vec::IntoIter<&'a str>>,
    out: String,
}

fn num(s: &str) -> u32 {
    s.parse().unwrap_or_else(|_| panic!("bad number {s}"))
}

fn is_eqn(token: &str) -> bool {
    token.starts_with('t') || token.contains('@')
}

impl<'a> Asm<'a> {
    fn next(&mut self) -> &'a str {
        self.tokens.next().expect("unexpected end of program")
    }

    fn emit(&mut self, bits: &str) {
        self.out.push_str(bits);
    }

    fn index(&mut self, mut n: u32) {
        while n > 0 {
            self.emit(if n & 1 == 1 { "11" } else { "10" });
            n >>= 1;
        }
        self.emit("0");
    }

    fn command(&mut self, keyword: &str) {
        match keyword {
            "define" => {
                self.emit("00");
                (0..3).for_each(|_| self.term());
            }
            "rewrite" => {
                self.emit("01");
                self.fact();
                for step in path(self.next()) {
                    self.emit(match step {
                        Step::S => "01",
                        Step::A => "10",
                        Step::B => "11",
                    });
                }
                self.emit("00");
                match self.tokens.next_if(|t| is_eqn(t)) {
                    Some(eqn) => {
                        self.emit("0");
                        self.eqn(eqn);
                    }
                    None => self.emit("1"),
                }
            }
            "induct" => {
                self.emit("10");
                let f = self.next();
                self.index(num(f.strip_prefix('f').unwrap()));
                self.term();
                self.term();
                (0..3).for_each(|_| self.fact());
            }
            "qed" => {
                self.emit("11");
                let eqn = self.next();
                self.eqn(eqn);
                self.term();
                self.term();
            }
            _ => panic!("bad keyword {keyword}"),
        }
    }

    fn fact(&mut self) {
        let token = self.next();
        if is_eqn(token) {
            self.emit("1");
            self.eqn(token);
        } else {
            self.emit("0");
            self.term_from(token);
        }
    }

    fn eqn(&mut self, token: &str) {
        if let Some((f, case)) = token.split_once('@') {
            self.emit("0");
            self.index(num(f.strip_prefix('f').unwrap()));
            self.emit(match case {
                "e" => "0",
                "0" => "10",
                "1" => "11",
                _ => panic!("bad case {token}"),
            });
        } else {
            self.emit("1");
            self.index(num(token.strip_prefix('t').unwrap()));
        }
    }

    fn term(&mut self) {
        let token = self.next();
        self.term_from(token);
    }

    /// Bits, then `e`, a variable, or a call (whose arguments follow as further tokens).
    fn term_from(&mut self, token: &str) {
        let (bits, rest) = match token.split_once('.') {
            Some(split) => split,
            None if token.starts_with(['0', '1']) => (token, "e"),
            None => ("", token),
        };
        for b in bits.chars() {
            self.emit("01");
            self.emit(if b == '1' { "1" } else { "0" });
        }
        match rest.split_at(1) {
            ("e", "") => self.emit("00"),
            ("v", n) => {
                self.emit("10");
                self.index(num(n));
            }
            ("f", n) => {
                self.emit("11");
                self.index(num(n));
                self.term();
                self.term();
            }
            _ => panic!("bad term {token}"),
        }
    }
}
