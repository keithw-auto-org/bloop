//! Facts about strings, conditions, and pairs that the rest of the proof uses
//! as rewriting rules.

use bloop::Term;
use bloop_raw_text::functions::*;
use bloop_prove::*;

pub fn app(a: &Term, b: &Term) -> Term {
    call(APPEND, a, b)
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
        let t = p.induct(APPEND, &E, &V0, &[]);
        p.rule(t);
        let t = p.induct(APPEND, &app(&V1, &V2), &app(&app(&V0, &V1), &V2), &[]);
        p.rule_back(&t);
        // Conditions, grouped to the right, and not repeated.
        let t = p.induct(AND, &and(&V1, &V2), &and(&and(&V0, &V1), &V2), &[]);
        p.rule_back(&t);
        let t = p.induct(AND, &V1, &and(&V0, &and(&V0, &V1)), &[]);
        p.rule_back(&t);
        p.prove_rule(&and(&V0, &V0), &V0, &[(0, 1)]);

        let always = p.define(|f| [yes(), one(f, &V0), one(f, &V0)]);
        let replace = equality(p, always);
        p.use_cases(AND, EQUAL, replace);

        // Pairs of strings, which unpair and after take apart.
        let s = Strings { rev: 0, always, then: 0 };
        p.both_rule(APPEND, &E, &one(UNPAIR, &s.pair(&V0, &V1)), &V0, &[]);
        let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
        p.both_rule(f, &V1, &one(AFTER, &s.pair(&V0, &V1)), &V1, &[]);
        let f = p.define(|f| {
            let rest = call(f, &V0, &V1);
            [one(CODE, &V1), lit("10", &rest), lit("11", &rest)]
        });
        let apart = app(&one(CODE, &V0), &one(CODE, &V1));
        p.both_rule(f, &V1, &one(CODE, &app(&V0, &V1)), &apart, &[]);

        // Reversing.
        let rev = p.define(|f| {
            let rest = one(f, &V0);
            [E, app(&rest, &lit("0", &E)), app(&rest, &lit("1", &E))]
        });
        let t = p.induct(REVAPP, &V1, &app(&one(rev, &V0), &V1), &[]);
        p.rule(t);

        let then = p.define(|_| [E, E, tagged(&app(&V1, &V0))]);
        distribute(p, |z| call(then, z, &V2));
        Strings { rev, then, ..s }
    }

    /// The pair of a and b: `pairs a`, then b.
    pub fn pair(&self, a: &Term, b: &Term) -> Term {
        app(&one(CODE, a), &lit("0", b))
    }
}

/// Proves what equality needs to say: that a string equals itself, that the
/// answer is e or 1, and that if two strings are equal, one can replace the other.
fn equality(p: &mut Prover, always: u32) -> Thm {
    let same = call(EQUAL, &V0, &V1);
    p.both_rule(always, &V1, &call(EQUAL, &V0, &V0), &yes(), &[]);
    p.both_rule(EQUAL, &V1, &and(&same, &yes()), &same, &[(1, 1)]);
    // Both sides are found by comparing a bit, then the rest: `keep b z` puts
    // the bit back in front of z, which is marked with a 1 if there is one.
    let keep = p.define(|_| [E, E, tagged(&app(&V1, &V0))]);
    distribute(p, |z| call(keep, z, &V2));
    let f = p.define(|f| {
        let go = |starts, b| {
            let rest = call(f, &V0, &one(TAIL, &V1));
            and(&one(starts, &V1), &call(keep, &rest, &lit(b, &E)))
        };
        [and(&not(&V1), &yes()), go(STARTS0, "0"), go(STARTS1, "1")]
    });
    let [l, r] = [V0, V1].map(|v| and(&same, &tagged(&v)));
    let marked = p.both(f, &V1, &l, &r, &[(1, 1)]);
    distribute(p, |z| one(TAIL, z));
    let t = p.within(&one(TAIL, &HOLE), &marked);
    p.simplify(&t)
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

/// If `and c a = and c b`, a can be replaced by b anywhere after an `and c`: this gives
/// `and c t[a] = and c t[b]`, where t has a hole. `or` is a function for a choice.
pub fn inside_if(p: &mut Prover, or: u32, c: &Term, a: &Term, b: &Term, same: &Thm, t: &Term) -> Thm {
    let or = |a: &Term, b: &Term| call(or, a, b);
    let fill = |x: &Term| subst(t, &[(9, x.clone())]);
    // a is b if c, and otherwise a.
    let either = p.prove(&or(&and(&V0, &V1), &and(&not(&V0), &V1)), &V1, &[(0, 1)]);
    let split = p.inst(&either, &[(0, c.clone()), (1, a.clone())]);
    let split = p.sym(&split);
    let same = p.within(&or(&HOLE, &and(&not(c), a)), same);
    let replaced = p.trans(&split, &same);
    let replaced = p.within(&and(c, t), &replaced);
    // Then it only matters whether c is empty.
    let (vc, va, vb) = (Term::var(7), Term::var(8), Term::var(6));
    let l = and(&vc, &fill(&or(&and(&vc, &vb), &and(&not(&vc), &va))));
    let chosen = p.prove(&l, &and(&vc, &fill(&vb)), &[(7, 1)]);
    let chosen = p.inst(&chosen, &[(7, c.clone()), (8, a.clone()), (6, b.clone())]);
    p.trans(&replaced, &chosen)
}
