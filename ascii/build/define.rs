//! What the generators of the definitions share: terms, and a list of
//! definitions that says what number each one gets.

use crate::decimal::{AND, APPEND, NOT};
use bloop::{Command, Term};

pub const E: Term = Term::e();
pub const V0: Term = Term::var(0);
pub const V1: Term = Term::var(1);

pub fn call(f: u32, a: Term, b: Term) -> Term {
    Term::call(f, a, b)
}

/// `bits`, then `rest`.
pub fn lit(bits: &str, rest: Term) -> Term {
    rest.after(bits.bytes().map(|b| match b {
        b'0' => false,
        b'1' => true,
        _ => panic!("invalid bit in {bits:?}"),
    }))
}

pub fn and(c: Term, x: Term) -> Term {
    call(AND, c, x)
}

pub fn not(c: Term) -> Term {
    call(NOT, c, E)
}

pub fn append(x: Term, y: Term) -> Term {
    call(APPEND, x, y)
}

/// `yes` if c is nonempty, and `no` if it's empty.
pub fn and_or(c: Term, yes: Term, no: Term) -> Term {
    append(and(c.clone(), yes), and(not(c), no))
}

/// ASCII text: each byte's bits, least significant first.
pub fn ascii(s: &str) -> String {
    s.bytes().flat_map(|b| (0..8).map(move |i| if b >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// `zero` or `one`, by the bit `b`.
pub fn pick<T>(b: bool, zero: T, one: T) -> T {
    if b { one } else { zero }
}

/// The definitions so far, numbered from 0.
#[derive(Default)]
pub struct Defs(pub Vec<Command>);

impl Defs {
    /// The number the next definition will get.
    pub fn next(&self) -> u32 {
        self.0.len() as u32
    }

    pub fn define(&mut self, base: Term, step0: Term, step1: Term) -> u32 {
        self.0.push(Command::Define([base, step0, step1]));
        self.next() - 1
    }

    /// A function of its second argument: callers pass `e` first.
    pub fn define_param(&mut self, body: Term) -> u32 {
        self.define(body, E, E)
    }

    /// A function of its first argument that isn't recursive: `body` for each
    /// of the three forms of that.
    pub fn unary(&mut self, body: impl Fn(Term) -> Term) -> u32 {
        self.define(body(E), body(lit("0", V0)), body(lit("1", V0)))
    }

    /// A recursive function, given its own number.
    pub fn define_rec(&mut self, bodies: impl FnOnce(u32) -> [Term; 3]) -> u32 {
        let [base, step0, step1] = bodies(self.next());
        self.define(base, step0, step1)
    }
}
