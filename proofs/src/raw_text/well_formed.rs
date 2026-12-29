//! Proves that a string is a Bloop program exactly if the printer doesn't reject it.
//!
//! `WELL_FORMED` and the printer both read a program with a stack of what still has to
//! come. But they don't have the same things on it: the printer also has to know where
//! to put spaces. So this translates the printer's stack to the other. It's the only
//! place that uses more of Bloop's own functions than that one.

use crate::strings::*;
use bloop::Term;
use bloop::grammar::{self, KINDS, WELL_FORMED};
use bloop_raw_text::functions::*;
use bloop_raw_text::symbols::{SYMBOL_BITS, SYMBOLS, Sym, Sym::*};
use bloop_prove::*;

/// What a symbol of the printer is for the grammar, if it can go on from there.
fn translated(symbol: Sym) -> Option<u32> {
    Some(match symbol {
        Err => return None,
        Cmd | Nl => grammar::COMMANDS,
        Cmd0 => grammar::COMMAND0,
        Cmd1 => grammar::COMMAND1,
        TermF | TermR => grammar::TERM,
        TermF0 | TermR0 => grammar::TERM0,
        TermF1 | TermR1 => grammar::TERM1,
        BitF | BitR => grammar::BIT_TERM,
        IdxM => grammar::INDEX,
        IdxD => grammar::DIGIT,
        Fact => grammar::FACT,
        Eqn => grammar::EQUATION,
        Case => grammar::CASE,
        Case1 => grammar::BIT,
        PathS => grammar::PATH,
        PathS0 => grammar::PATH0,
        PathS1 | Path1 => grammar::BIT_PATH,
        Path => grammar::MORE,
        Path0 => grammar::MORE0,
        Just => grammar::HOW,
    })
}

/// How something is on the grammar's stack. If it's nothing, this is what isn't
/// anything there either.
fn code(kind: Option<u32>) -> String {
    match kind {
        Some(kind) => "1".repeat(kind as usize) + "0",
        None => "1".repeat(KINDS as usize),
    }
}

/// After an index's symbol, a stack has its bits so far, as pairs of a 1 and a bit, and
/// then a 0. These are the states in which those are copied: before a pair, and in one.
const PAIRS: [&str; 2] = ["00000", "00001"];
const _: () = assert!(SYMBOL_BITS == 5);

/// What to do for a bit of the printer's stack: what is there instead, and the next
/// state. A state is what has been read of a symbol, or one of `PAIRS`.
fn step(state: &str, bit: &str) -> (String, String) {
    let nothing = String::new;
    if state == PAIRS[0] {
        let next = if bit == "1" { PAIRS[1].into() } else { nothing() };
        return (bit.into(), next);
    }
    if state == PAIRS[1] {
        return (bit.into(), PAIRS[0].into());
    }
    let read = format!("{state}{bit}");
    if read.len() != SYMBOL_BITS {
        return (nothing(), read);
    }
    let symbol = SYMBOLS.iter().find(|symbol| symbol.code() == read);
    let is_index = matches!(symbol, Some(IdxM | IdxD));
    let kind = symbol.and_then(|&symbol| translated(symbol));
    (code(kind), if is_index { PAIRS[0].into() } else { nothing() })
}

/// What is there instead of the rest, if the stack ends in a state. It's nothing if it
/// ends with a symbol, and otherwise something that isn't right either.
fn ending(state: &str) -> String {
    match state {
        "" | "00001" => String::new(),
        "00000" => "1".into(),
        _ => code(None),
    }
}

/// Defines a function that gives a string for each state.
fn by_state(p: &mut Prover, f: &dyn Fn(&str) -> String) -> u32 {
    fn after(p: &mut Prover, f: &dyn Fn(&str) -> String, state: &str) -> u32 {
        let value = lit(&f(state), &E);
        if state.len() == SYMBOL_BITS {
            return p.define(|_| [value.clone(), value.clone(), value]);
        }
        let [zero, one_] = ["0", "1"].map(|b| after(p, f, &format!("{state}{b}")));
        p.define(|_| [value, one(zero, &V0), one(one_, &V0)])
    }
    after(p, f, "")
}

/// Proves `well_formed x = nul_free (print x)`.
pub(super) fn domain(p: &mut Prover) -> Thm {
    // The translation of a stack, from a state.
    let outputs = ["0", "1"].map(|b| by_state(p, &|state| step(state, b).0));
    let states = ["0", "1"].map(|b| by_state(p, &|state| step(state, b).1));
    let ending = by_state(p, &|state| ending(state));
    let translate = p.define(|f| {
        let go = |b: usize| app(&one(outputs[b], &V1), &call(f, &V0, &one(states[b], &V1)));
        [one(ending, &V1), go(0), go(1)]
    });
    let translated = |q: &Term| call(translate, q, &E);

    // The grammar has helpers of its own, which do the same as these.
    p.prove_rule(&one(grammar::NOT, &V0), &one(NOT, &V0), &[(0, 1)]);
    p.prove_rule(&one(grammar::TAIL, &V0), &one(TAIL, &V0), &[(0, 1)]);
    for (theirs, ours) in [
        (grammar::APPEND, APPEND), (grammar::DROP, DROP), (grammar::UNPAIR, UNPAIR),
        (grammar::AFTER, AFTER),
    ] {
        p.both_rule(ours, &V1, &call(theirs, &V0, &V1), &call(ours, &V0, &V1), &[(1, 1)]);
    }

    // It's empty only for an empty stack.
    let depth = SYMBOL_BITS as u32;
    let not = |t: &Term| one(NOT, t);
    p.prove_rule(&not(&translated(&V0)), &not(&V0), &[(0, depth)]);
    p.prove_rule(&call(EQUAL, &V0, &E), &not(&V0), &[(0, 1)]);

    // At the end, the printer prints a NUL if something is left on the stack. If not, it
    // may print a line feed.
    let left = not(&not(&V0));
    let nul = and(&left, &lit("00000000", &E));
    let line_feed = and(&not(&V0), &lit("01010000", &E));
    for end in [nul.clone(), app(&line_feed, &nul)] {
        p.prove_rule(&one(NUL_FREE, &end), &not(&V0), &[(0, 1)]);
    }

    // It doesn't change an index's bits, and translates what is after them. Here v1 is
    // empty before a pair, and not in one.
    let pairs = app(&lit("0000", &E), &app(&and(&V1, &yes()), &and(&not(&V1), &lit("0", &E))));
    let copied = call(translate, &V0, &pairs);
    let same = p.define(|f| {
        let on = |t: &Term| call(f, &V0, t);
        [E, and(&V1, &lit("0", &on(&E))), app(&and(&V1, &yes()), &on(&not(&V1)))]
    });
    let l = call(UNPAIR, &copied, &V1);
    let same = p.both(same, &V1, &l, &call(UNPAIR, &V0, &V1), &[(1, 1)]);
    let after = p.define(|f| {
        let on = |t: &Term| call(f, &V0, t);
        [E, app(&and(&V1, &on(&E)), &and(&not(&V1), &translated(&V0))), on(&not(&V1))]
    });
    let l = call(AFTER, &copied, &V1);
    let after = p.both(after, &V1, &l, &translated(&call(AFTER, &V0, &V1)), &[(1, 1)]);
    for t in [same, after] {
        let t = p.inst(&t, &[(1, E)]);
        let t = p.simplify(&t);
        p.rule(t);
    }

    // Nothing is accepted from an empty stack, or from what isn't anything.
    let never = p.define(|f| [E, one(f, &V0), one(f, &V0)]);
    p.both_rule(never, &V1, &call(grammar::FROM, &V0, &E), &E, &[]);
    p.prove_rule(&call(grammar::FROM, &V0, &lit(&code(None), &V1)), &E, &[(0, 1)]);

    // From any stack q, the grammar accepts x exactly if what the printer prints from q
    // has no NUL. By induction on x, where q becomes the next stack. That looks at a
    // symbol of the stack, and at the end of an index also at the last pair of bits.
    // What is printed for an index never has a NUL, by the rule for decimals.
    let clean = one(NUL_FREE, &call(RUN, &V0, &V1));
    let accepted = call(grammar::FROM, &V0, &translated(&V1));
    let base = subst(&clean, &[(0, E)]);
    let from = p.define(|f| {
        let go = |b| call(f, &V0, &one(NEXT, &lit(b, &V1)));
        [base, go("0"), go("1")]
    });
    let t = p.both(from, &V1, &accepted, &clean, &[(1, depth + 2)]);

    // Both start between commands.
    let start = lit(&code(Some(grammar::COMMANDS)), &E);
    p.prove_rule(&one(WELL_FORMED, &V0), &call(grammar::FROM, &V0, &start), &[(0, 1)]);
    let t = p.inst(&t, &[(1, lit(&Cmd.code(), &E))]);
    let t = p.simplify(&t);
    let l = p.simp(&one(WELL_FORMED, &V0));
    let r = p.simp(&one(NUL_FREE, &one(RAW_PRINT, &V0)));
    let r = p.sym(&r);
    let t = p.trans(&l, &t);
    p.trans(&t, &r)
}
