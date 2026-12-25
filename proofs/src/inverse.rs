//! Consequences of a guarded left inverse. The only string library
//! operations used here are conjunction and equality.

use crate::strings::{and, yes};
use bloop::{Tail, Term};
use bloop_ascii::functions::{AND, EQUAL};
use bloop_prove::*;

/// Given g(f(x)) => r(f(x)) = x, prove
/// g(f(x)) ∧ (f(x) = f(y)) = g(f(x)) ∧ (x = y).
/// Requires the basic string rules and g(z) ∧ 1 = g(z).
pub(crate) fn injective_from_left_inverse(
    p: &mut Prover,
    f: u32,
    g: u32,
    r: u32,
    inverse: &Thm,
) -> Thm {
    let guard = one(g, &one(f, &V0));
    assert_eq!(*inverse.l, and(&guard, &one(r, &one(f, &V0))));
    assert_eq!(*inverse.r, and(&guard, &V0));
    p.rule(inverse.clone());
    let equal = |a: &Term, b: &Term| call(EQUAL, a, b);
    let same = equal(&V0, &V1);
    let replace = p.replace();

    let texts = [V0, V1].map(|v| one(f, &v));
    let same_text = equal(&texts[0], &texts[1]);
    let replace_text = p.inst(&replace, &[(0, texts[0].clone()), (1, texts[1].clone())]);

    // Apply the guarded inverse to both sides, then transport the
    // guard across the same equality.
    let parsed = and(&one(g, &HOLE), &one(r, &HOLE));
    let t = given(p, &replace_text, &parsed, &[]);
    let same_guard = given(p, &replace_text, &one(g, &HOLE), &[]);
    let same_guard = p.sym(&same_guard);
    let same_guard = p.within(&and(&HOLE, &V1), &same_guard);
    let same_guard = p.simplify(&same_guard);
    let t = p.trans(&t, &same_guard);
    let condition = and(&same_text, &guard);
    let [l, r] = [V0, V1].map(|v| p.simp(&and(&condition, &v)));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    let t = p.trans(&t, &r);
    let forward = given(p, &t, &equal(&V2, &HOLE), &[(2, V0)]);
    // The reverse implication follows by applying f to both sides.
    let text_of_hole = one(f, &HOLE);
    let backward = given(p, &replace, &equal(&V2, &text_of_hole), &[(2, texts[0].clone())]);
    let backward = p.sym(&backward);

    // Put together, after swapping conditions.
    let l = and(&V0, &and(&V1, &yes()));
    let r = and(&V1, &and(&V0, &yes()));
    let swap = p.prove(&l, &r, &[(0, 1), (1, 1)]);
    let swapped = |p: &mut Prover, a: &Term, b: &Term| {
        let t = p.inst(&swap, &[(0, a.clone()), (1, b.clone())]);
        p.simplify(&t)
    };
    let t = swapped(p, &guard, &same_text);
    let t = p.trans(&t, &forward);
    let u = swapped(p, &same_text, &guard);
    let u = p.within(&and(&HOLE, &same), &u);
    let u = p.simplify(&u);
    let t = p.trans(&t, &u);
    let u = swapped(p, &same_text, &same);
    let u = p.trans(&u, &backward);
    let u = p.within(&and(&guard, &HOLE), &u);
    p.trans(&t, &u)
}

/// From `and g u = and g w`, `and g c(u) = and g c(w)`, where `c` marks
/// the places with `HOLE`. It may use v2, which then gets a value in `s`.
pub(crate) fn given(p: &mut Prover, t: &Thm, c: &Term, s: &[(u32, Term)]) -> Thm {
    let at = |z: &Term| subst(c, &[(9, z.clone())]);
    let inside = p.induct(AND, &at(&V1), &and(&V0, &at(&and(&V0, &V1))), &[]);
    let (Tail::Call(_, g, u), Tail::Call(_, _, w)) = (&t.l.tail, &t.r.tail) else {
        panic!("not an implication: {}", show(&t.l))
    };
    let [a, b] = [u, w].map(|z| {
        p.inst(&inside, &[&[(0, (**g).clone()), (1, (**z).clone())], s].concat())
    });
    let t = p.within(&subst(&and(g, &at(&HOLE)), s), t);
    let t = p.trans(&a, &t);
    let b = p.sym(&b);
    let t = p.trans(&t, &b);
    p.simplify(&t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::strings::Strings;
    use bloop_ascii::{PRINTER, functions::{NONEMPTY, TAIL}, parse};

    #[test]
    fn a_tag_has_a_left_inverse() {
        let lib = parse(PRINTER).unwrap();
        let keep = lib.len();
        let mut p = Prover::new(lib);
        Strings::new(&mut p);
        let guard = |t: &Term| one(NONEMPTY, t);
        p.prove_rule(&and(&guard(&V0), &yes()), &guard(&V0), &[(0, 1)]);
        let tag = p.define(|_| [yes(), lit("10", &V0), lit("11", &V0)]);
        let x = one(tag, &V0);
        let y = one(tag, &V1);
        let g = guard(&x);
        let inverse = p.prove(&and(&g, &one(TAIL, &x)), &and(&g, &V0), &[(0, 1)]);
        let t = injective_from_left_inverse(&mut p, tag, NONEMPTY, TAIL, &inverse);
        assert_eq!(*t.l, and(&g, &call(EQUAL, &x, &y)));
        assert_eq!(*t.r, and(&g, &call(EQUAL, &V0, &V1)));
        p.qed(&t);
        bloop::check_commands(p.finish(keep).program).unwrap();
    }
}
