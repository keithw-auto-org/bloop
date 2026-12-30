//! What the generators of the definitions share: terms, and a list of
//! definitions that says what number each one gets.

use crate::decimal::{AND, APPEND, NOT};
use bloop::{Command, Tail, Term};
use std::collections::HashMap;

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
pub struct Defs {
    pub list: Vec<Command>,
    /// The functions that tables are made of, by what they were made from.
    tables: HashMap<String, u32>,
}

impl Defs {
    /// Only those of the layer below.
    pub fn new() -> Defs {
        Defs { list: bloop::definitions(), tables: HashMap::new() }
    }

    /// The number the next definition will get.
    pub fn next(&self) -> u32 {
        self.list.len() as u32
    }

    pub fn define(&mut self, base: Term, step0: Term, step1: Term) -> u32 {
        self.list.push(Command::Define([base, step0, step1]));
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

    /// The same for a function of both arguments, which isn't recursive either.
    #[allow(dead_code)]
    pub fn unary_with(&mut self, body: impl Fn(Term, Term) -> Term) -> u32 {
        self.define(body(E, V1), body(lit("0", V0), V1), body(lit("1", V0), V1))
    }

    /// A recursive function, given its own number.
    pub fn define_rec(&mut self, bodies: impl FnOnce(u32) -> [Term; 3]) -> u32 {
        let [base, step0, step1] = bodies(self.next());
        self.define(base, step0, step1)
    }

    /// A function that looks something up by the first `width` bits of its
    /// argument: `row` says what it is for each, where `v0` is what follows
    /// them. For a shorter argument it is `other`.
    pub fn table(&mut self, width: usize, other: Term, row: impl Fn(&str) -> Term) -> u32 {
        self.table_with(E, width, other, row)
    }

    /// The same, where all functions that this takes pass on `second`. If that is `v1`,
    /// the rows can use their second argument.
    pub fn table_with(
        &mut self, second: Term, width: usize, other: Term, row: impl Fn(&str) -> Term,
    ) -> u32 {
        let whole = self.table_from("", width, &other, &row, &second);
        match whole.tail {
            Tail::Call(f, ..) => f,
            // It's the same everywhere.
            _ => self.define(other.clone(), other.clone(), other),
        }
    }

    /// The same for the bits after `prefix`. There is a function for each
    /// prefix, except where there is only `other` to be found.
    fn table_from(
        &mut self,
        prefix: &str,
        width: usize,
        other: &Term,
        row: &impl Fn(&str) -> Term,
        second: &Term,
    ) -> Term {
        if prefix.len() == width {
            return row(prefix);
        }
        let [zero, one] =
            ["0", "1"].map(|b| self.table_from(&format!("{prefix}{b}"), width, other, row, second));
        if zero == *other && one == *other {
            return other.clone();
        }
        // The same function may do for several prefixes.
        let same = format!("{other:?} {zero:?} {one:?} {second:?}");
        let f = match self.tables.get(&same) {
            Some(&f) => f,
            None => self.define(other.clone(), zero, one),
        };
        self.tables.insert(same, f);
        call(f, V0, second.clone())
    }
}
