//! What all of the generators use: how to write choices and pairs, and a way to go over text.

use crate::decimal::*;
use crate::define::*;
use bloop::Term;
use std::sync::OnceLock;

pub fn one(f: u32, x: Term) -> Term {
    call(f, x, E)
}

/// x without its first bits.
pub fn tails(count: usize, x: Term) -> Term {
    (0..count).fold(x, |x, _| one(TAIL, x))
}

/// Whether x starts with this bit.
pub fn starts(b: &str, x: Term) -> Term {
    one(if b == "0" { STARTS0 } else { STARTS1 }, x)
}

static OR: OnceLock<u32> = OnceLock::new();

/// x, unless it's empty, and otherwise y. This is for a choice, where one of the two is
/// empty. `append` would do too, but it's meant for putting strings together.
pub fn or(x: Term, y: Term) -> Term {
    call(*OR.get().expect("it's defined first"), x, y)
}

/// x if c isn't empty, and otherwise y.
pub fn choose(c: Term, x: Term, y: Term) -> Term {
    or(and(c.clone(), x), and(not(c), y))
}

static AFTER_CODE: OnceLock<u32> = OnceLock::new();

/// Two strings as one: the first as an index code, so that one can see where it ends.
pub fn pair(a: Term, b: Term) -> Term {
    append(one(CODE, a), lit("0", b))
}

/// The first part of a pair.
pub fn part(x: Term) -> Term {
    call(UNPAIR, x, E)
}

/// The second part. Raw text has a function for this as well, but it goes over all of that.
pub fn after(x: Term) -> Term {
    call(*AFTER_CODE.get().expect("it's defined first"), x, E)
}

/// The characters that mean something, somewhere. All others are treated alike.
const SPECIAL: &[u8] =
    b" \t\n#()@.0123456789evfdriqtSAB\x81\x82\x83\x84\x85\x86\x87\x88";
const KIND_WIDTH: usize = 6;
const _: () = assert!(SPECIAL.len() < 1 << KIND_WIDTH);

/// What a function that goes over characters has before its state, at the start of one.
pub const FIRST_BIT: &str = "11111110";

/// The bits of some bytes.
pub fn bytes(text: &[u8]) -> String {
    let bits = |b: &u8| (0..8).map(|i| if b >> i & 1 == 1 { '1' } else { '0' }).collect::<String>();
    text.iter().map(bits).collect()
}

pub struct Helpers {
    /// The first bits of x, as many as p has.
    pub take: u32,
    /// x with p after its first 0.
    pub insert: u32,
}

impl Helpers {
    pub fn define(d: &mut Defs) -> Helpers {
        OR.set(d.define(V1, lit("0", V0), lit("1", V0))).expect("this is done once");
        // p isn't empty after a 1, before the bit that it says there is.
        let of_code = d.define_rec(|n| {
            [E, or(and(not(V1), V0), and(V1, call(n, V0, E))), call(n, V0, not(V1))]
        });
        AFTER_CODE.set(of_code).expect("this is done once");
        let take = d.define_rec(|n| {
            let rest = || call(n, V0, one(TAIL, V1));
            [E, and(V1, lit("0", rest())), and(V1, lit("1", rest()))]
        });
        // x with p after its first 0.
        let insert = d.define_rec(|n| [E, lit("0", append(V1, V0)), lit("1", call(n, V0, V1))]);
        Helpers { take, insert }
    }

    pub fn functions() -> Vec<(&'static str, u32)> {
        vec![("OR", *OR.get().unwrap()), ("AFTER_CODE", *AFTER_CODE.get().unwrap())]
    }

    /// A function that goes over a text by characters. `step` says what to put out for one
    /// and what is next, by the state, which has this width, and the character, if it's one
    /// of `SPECIAL`. In both, v0 is what p has after the state, and v1 the character. `end`
    /// is what to put out when the text ends.
    pub fn by_characters(
        &self, d: &mut Defs, width: usize, step: impl Fn(&str, Option<u8>) -> (Term, Term),
        end: impl Fn(&str) -> Term,
    ) -> u32 {
        // First, which of those it is, so that the tables don't have to have all characters.
        let kind = |c: Option<u8>| {
            let n = c.map_or(0, |c| 1 + SPECIAL.iter().position(|&s| s == c).unwrap());
            format!("{n:0KIND_WIDTH$b}")
        };
        // This puts that in place of the character, whose last bit comes first here.
        let kinds = d.table(8, E, |key| {
            let c = key.bytes().fold(0, |n, b| n << 1 | u8::from(b == b'1'));
            lit(&kind(SPECIAL.contains(&c).then_some(c)), V0)
        });
        let row = |key: &str| {
            let n = usize::from_str_radix(&key[..KIND_WIDTH], 2).unwrap();
            let c = if n == 0 { Some(None) } else { SPECIAL.get(n - 1).map(|&c| Some(c)) };
            c.map_or((E, E), |c| step(&key[KIND_WIDTH..], c))
        };
        let out = d.table_with(V1, KIND_WIDTH + width, E, |key| row(key).0);
        let next = d.table_with(V1, KIND_WIDTH + width, E, |key| row(key).1);
        let end = d.table(width, E, end);
        // p has a 1 for each bit that comes before the last one of a character, a 0, the
        // character's bits so far, the last one first, and then the state. This doesn't look
        // at any bit before its turn, so that the evaluator can go over many at once.
        d.define_rec(|n| {
            let go = |b: &str| {
                let last = || one(STARTS0, V1);
                let key = || lit(b, one(TAIL, V1));
                let character = || call(REVAPP, call(self.take, key(), lit(&"1".repeat(8), E)), E);
                let on = |f: u32| call(f, one(kinds, key()), character());
                let after = lit(FIRST_BIT, on(next));
                let more = call(self.insert, one(TAIL, V1), lit(b, E));
                let state = or(and(last(), after), and(one(STARTS1, V1), more));
                append(and(last(), on(out)), call(n, V0, state))
            };
            [one(end, tails(8, V1)), go("0"), go("1")]
        })
    }
}
