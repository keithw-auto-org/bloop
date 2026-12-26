//! The generator for the function that says what a program in canonical ASCII
//! means: what it defines and what it claims, without the proof.
//!
//! It gives a Bloop program again, with the same `define`s and `qed`s. Each
//! `qed` cites t0, since which theorem has the statement is part of the proof.

use crate::decimal::TAIL;
use crate::define::*;
use crate::symbols::{SYMBOL_BITS, SYMBOLS, Sym, Sym::*, stack_code};
use bloop::Term;

/// What to do with the bits that are read.
#[derive(Clone, Copy)]
enum Mode {
    /// Leave them out. This is also how a command starts, until its kind is known.
    Drop,
    /// Copy them.
    Copy,
    /// Leave out the theorem that a `qed` cites, and then copy the statement.
    Statement,
}

impl Mode {
    const ALL: [Mode; 3] = [Mode::Drop, Mode::Copy, Mode::Statement];

    fn code(self) -> &'static str {
        match self {
            Mode::Drop => "00",
            Mode::Copy => "10",
            Mode::Statement => "11",
        }
    }
}

/// The bits to give for the bit `b`, and the next mode, with `sym` on top of
/// the printer's stack.
fn rule(mode: Mode, sym: Sym, b: bool) -> (&'static str, Mode) {
    let copy = (pick(b, "0", "1"), Mode::Copy);
    match (mode, sym) {
        // The first bit of a command. The second one says which it is.
        (_, Cmd | Nl) => ("", Mode::Drop),
        (_, Cmd0) => pick(b, ("00", Mode::Copy), ("", Mode::Drop)), // define, rewrite
        (_, Cmd1) => pick(b, ("", Mode::Drop), ("1110", Mode::Statement)), // induct, qed t0
        (Mode::Drop, _) => ("", Mode::Drop),
        (Mode::Copy, _) | (Mode::Statement, TermF) => copy,
        (Mode::Statement, _) => ("", Mode::Statement),
    }
}

/// Adds the definitions, given the number of the printer's `NEXT`, which
/// follows the stack, and gives the numbers of its two tables, of the function
/// that takes a program and a state, and of the main one.
pub fn generate(d: &mut Defs, next: u32) -> [(&'static str, u32); 4] {
    // The state is the mode, and then the printer's stack. These say what to
    // give for an input bit and then the state, and what the next mode is.
    let row = |key: &str| {
        let (b, mode, sym) = (&key[..1], &key[1..3], &key[3..]);
        let mode = Mode::ALL.into_iter().find(|m| m.code() == mode)?;
        let sym = SYMBOLS.get(usize::from_str_radix(sym, 2).unwrap())?;
        Some(rule(mode, *sym, b == "1"))
    };
    let width = 1 + 2 + SYMBOL_BITS;
    let give = d.table(width, E, |key| lit(row(key).map_or("", |(bits, _)| bits), E));
    let drop = lit(Mode::Drop.code(), E);
    let mode = d.table(width, drop.clone(), |key| {
        row(key).map_or(drop.clone(), |(_, mode)| lit(mode.code(), E))
    });

    let one = |f: u32, x: Term| call(f, x, E);
    let run = d.define_rec(|n| {
        let go = |b| {
            let read = || lit(b, V1);
            let stack = one(next, lit(b, one(TAIL, one(TAIL, V1))));
            append(one(give, read()), call(n, V0, append(one(mode, read()), stack)))
        };
        [E, go("0"), go("1")]
    });
    let start = lit(&format!("{}{}", Mode::Drop.code(), stack_code(&[Cmd])), E);
    let main = d.unary(|x| call(run, x, start.clone()));
    [("MEANING_GIVE", give), ("MEANING_MODE", mode), ("MEANING_FROM", run), ("MEANING", main)]
}
