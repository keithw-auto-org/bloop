//! Facts about strings, conditions, and pairs that the rest of the proof uses
//! as rewriting rules.

use crate::prover::*;
use crate::{AFTER, AND, APP, NOT, PAIRS, REVAPP, UNPAIR};
use bloop::Term;

pub fn app(a: &Term, b: &Term) -> Term {
    call(APP, a, b)
}

/// b if a is nonempty, and otherwise empty. With a condition for a, the
/// equation `and a b = and a c` says that a implies b = c.
pub fn and(a: &Term, b: &Term) -> Term {
    call(AND, a, b)
}

pub fn not(a: &Term) -> Term {
    one(NOT, a)
}

/// True, as the printer's functions say it.
pub fn yes() -> Term {
    lit("1", &E)
}

/// `t`, marked with a 1 so that it is never empty.
pub fn tagged(t: &Term) -> Term {
    lit("1", t)
}

/// Functions on strings that the proof defines.
#[derive(Clone, Copy)]
pub struct Strings {
    /// x with a 1 before each bit, so that `pairs x` is this, then 0.
    pub px: u32,
    /// x reversed.
    pub rev: u32,
    /// Always true.
    pub always: u32,
    /// For a tagged z, `then z out` is z with `out` put in front, still tagged.
    pub then: u32,
}

impl Strings {
    pub fn new(p: &mut Prover) -> Strings {
        // Appending, with e, and grouped to the right.
        let t = p.induct(APP, &E, &V0, &[]);
        p.rule(t);
        let t = p.induct(APP, &app(&V1, &V2), &app(&app(&V0, &V1), &V2), &[]);
        p.rule_back(&t);
        // Conditions, grouped to the right, and not repeated.
        let t = p.induct(AND, &and(&V1, &V2), &and(&and(&V0, &V1), &V2), &[]);
        p.rule_back(&t);
        let t = p.induct(AND, &V1, &and(&V0, &and(&V0, &V1)), &[]);
        p.rule_back(&t);
        p.prove_rule(&and(&V0, &V0), &V0, &[(0, 1)]);

        // Pairs of strings, which unpair and after take apart.
        let px = p.define(|f| [E, lit("10", &one(f, &V0)), lit("11", &one(f, &V0))]);
        let s = Strings { px, rev: 0, always: 0, then: 0 };
        p.both_rule(PAIRS, &V1, &one(PAIRS, &V0), &s.pair(&V0, &E), &[]);
        p.both_rule(APP, &E, &one(UNPAIR, &s.pair(&V0, &V1)), &V0, &[]);
        let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
        p.both_rule(f, &V1, &one(AFTER, &s.pair(&V0, &V1)), &V1, &[]);
        let f = p.define(|f| {
            let rest = call(f, &V0, &V1);
            [one(px, &V1), lit("10", &rest), lit("11", &rest)]
        });
        let apart = app(&one(px, &V0), &one(px, &V1));
        p.both_rule(f, &V1, &one(px, &app(&V0, &V1)), &apart, &[]);

        // Reversing.
        let rev = p.define(|f| {
            let rest = one(f, &V0);
            [E, app(&rest, &lit("0", &E)), app(&rest, &lit("1", &E))]
        });
        let t = p.induct(REVAPP, &V1, &app(&one(rev, &V0), &V1), &[]);
        p.rule(t);

        let always = p.define(|f| [yes(), one(f, &V0), one(f, &V0)]);
        let then = p.define(|_| [E, E, tagged(&app(&V1, &V0))]);
        distribute(p, |z| call(then, z, &V2));
        Strings { rev, always, then, ..s }
    }

    /// The pair of a and b: `pairs a`, then b.
    pub fn pair(&self, a: &Term, b: &Term) -> Term {
        app(&one(self.px, a), &lit("0", b))
    }
}

/// The two parts of a pair.
pub fn parts(z: &Term) -> [Term; 2] {
    [one(UNPAIR, z), one(AFTER, z)]
}

/// Adds the rule `f(and v0 v1) = and v0 f(v1)`, for an f that takes e to e.
pub fn distribute(p: &mut Prover, f: impl Fn(&Term) -> Term) {
    let t = p.induct(AND, &f(&V1), &f(&and(&V0, &V1)), &[]);
    p.rule_back(&t);
}
