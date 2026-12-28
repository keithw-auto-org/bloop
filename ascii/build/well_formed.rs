//! Which bitstrings are Bloop programs, in the binary format. This is the function
//! `well_formed` of canonical ASCII as a layer.
//!
//! It's a grammar, and says nothing of how programs are printed. A stack holds the
//! nonterminals that are still to be read. It has the same form as the printer's, so
//! that a proof can use the same stack for both. And since both follow a program in
//! the same way, they turn out to share the functions that say what comes next.

use crate::decimal::DROP;
use crate::define::*;
use crate::symbols::{INDEX_BITS, SYMBOL_BITS, SYMBOLS, Sym, Sym::*, stack_code};
use bloop::Term;

fn push(symbols: &[Sym], rest: Term) -> Term {
    lit(&stack_code(symbols), rest)
}

fn start() -> Term {
    push(&[Cmd], E)
}

fn reject() -> Term {
    push(&[Err], E)
}

/// A partial index records its bits, newest first, as (1 b)* 0.
/// The first pair holds the most significant bit seen so far.
/// At the terminator allow zero (no pairs) or a most significant 1, followed
/// by at most `INDEX_BITS - 1` more pairs.
fn end_index(d: &mut Defs, unpair: u32, after: u32) -> u32 {
    let most = lit(&"1".repeat(INDEX_BITS - 1), E);
    let too_many = call(DROP, most, call(unpair, V0, E));
    let below = and(not(too_many.clone()), call(after, V0, E));
    let checked = append(below, and(too_many, reject()));
    let nonempty = d.define(reject(), reject(), checked);
    d.define(reject(), V0, call(nonempty, V0, E))
}

/// Consume one bit of a production. X is the stack below its top symbol.
fn production(symbol: Sym, bit: bool, end: u32) -> Term {
    let put = |syms: &[Sym]| push(syms, V0);
    let index = |then: &[Sym]| push(&[IdxM], lit("0", put(then)));
    match (symbol, bit) {
        (Err, _) | (PathS0, false) => reject(),
        (Cmd | Nl, false) => put(&[Cmd0]),
        (Cmd | Nl, true) => put(&[Cmd1]),
        (Cmd0, false) => put(&[TermF, TermF, TermF, Nl]),
        (Cmd0, true) => put(&[Fact, PathS, Just, Nl]),
        (Cmd1, false) => index(&[TermF, TermF, Fact, Fact, Fact, Nl]),
        (Cmd1, true) => put(&[Eqn, TermF, TermF, Nl]),

        (TermF, false) => put(&[TermF0]),
        (TermR, false) => put(&[TermR0]),
        (TermF, true) => put(&[TermF1]),
        (TermR, true) => put(&[TermR1]),
        (TermF0 | TermR0, false) => V0,
        (TermF0, true) => put(&[BitF]),
        (TermR0, true) => put(&[BitR]),
        (BitF | BitR, _) => put(&[TermR]),
        (TermF1 | TermR1, false) => index(&[]),
        (TermF1 | TermR1, true) => index(&[TermF, TermF]),
        (IdxM, false) => call(end, V0, E),
        (IdxM, true) => put(&[IdxD]),
        (IdxD, b) => push(&[IdxM], lit(pick(b, "10", "11"), V0)),

        (Fact, false) => put(&[TermF]),
        (Fact, true) | (Just, false) => put(&[Eqn]),
        (Eqn, false) => index(&[Case]),
        (Eqn, true) => index(&[]),
        (Case, true) => put(&[Case1]),
        (Case, false) | (Case1, _) | (Just, true) => V0,

        (PathS, false) => put(&[PathS0]),
        (PathS, true) => put(&[PathS1]),
        (Path, false) => put(&[Path0]),
        (Path, true) => put(&[Path1]),
        (Path0, false) => V0,
        (PathS0 | Path0, true) | (PathS1 | Path1, _) => put(&[Path]),
    }
}

/// Adds the functions, and gives the number of the one that takes a stack, and of
/// the one that starts with a command.
pub fn generate(d: &mut Defs, printer: impl Fn(&str) -> u32) -> [(&'static str, u32); 2] {
    let end = end_index(d, printer("UNPAIR"), printer("AFTER"));
    // For each bit, what is left on the stack, by the code of its top symbol.
    let next = [false, true].map(|bit| {
        d.table(SYMBOL_BITS, reject(), |code| {
            let symbol = SYMBOLS.iter().find(|sym| sym.code() == code);
            symbol.map_or_else(reject, |&sym| production(sym, bit, end))
        })
    });
    let equal = printer("EQUAL");
    let from = d.define_rec(|n| {
        let [zero, one_] = next.map(|next| call(n, V0, call(next, V1, E)));
        // Empty input is allowed. After a complete command only Nl remains.
        let at = |sym| call(equal, V1, push(&[sym], E));
        [append(at(Cmd), at(Nl)), zero, one_]
    });
    let well_formed = d.unary(|x| call(from, x, start()));
    [("WELL_FORMED_FROM", from), ("ASCII_WELL_FORMED", well_formed)]
}
