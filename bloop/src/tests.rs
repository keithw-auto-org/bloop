//! Unit tests of the checker's term operations and of `encode`. Tests that
//! check whole programs, written in canonical ASCII, are in the `ascii` crate.

mod encode;

use crate::eval::{Memo, normalize};
use crate::store::{Id, Store, Subst};
use crate::{Command, Step, Term, decode};

/// Bits, then `rest`.
fn bits(bits: &str, rest: Term) -> Term {
    rest.after(bits.bytes().map(|b| b == b'1'))
}

fn e() -> Term {
    Term::e()
}

fn var(x: u32) -> Term {
    Term::var(x)
}

fn call(f: u32, a: Term, b: Term) -> Term {
    Term::call(f, a, b)
}

/// Bits written as text, ignoring spaces.
fn to_bits(s: &str) -> Vec<bool> {
    s.bytes().filter(|b| !b.is_ascii_whitespace()).map(|b| b == b'1').collect()
}

#[test]
fn append_encoding_is_35_bits() {
    // `define v1 0.f0 v0 v1 1.f0 v0 v1`, as spelled out in the doc.
    let doc = to_bits("00  10 110  01 0 11 0 10 0 10 110  01 1 11 0 10 0 10 110");
    assert_eq!(doc.len(), 35);
    let step = |b| bits(b, call(0, var(0), var(1)));
    assert_eq!(decode(&doc).unwrap(), vec![Command::Define([var(1), step("0"), step("1")])]);
}

#[test]
fn identical_terms_have_equal_indices() {
    let mut s = Store::default();
    let t = || call(3, bits("01", var(2)), bits("0110", e()));
    assert_eq!(s.add(&t()), s.add(&t()));
    assert_ne!(s.add(&t()), s.add(&call(3, bits("01", var(2)), bits("011", e()))));
    // Built up one bit at a time, or all at once.
    let v2 = s.var(2);
    let one = s.bit(true, v2);
    assert_eq!(s.bit(false, one), s.add(&bits("01", var(2))));
}

#[test]
fn paths() {
    use Step::{A, B, S};
    let mut s = Store::default();
    let v3 = || var(3);
    let f0 = || call(0, var(3), var(4));
    for (t, path, part, replaced) in [
        (bits("01", v3()), vec![S], bits("1", v3()), bits("0", var(9))),
        (bits("01", v3()), vec![S, S], v3(), bits("01", var(9))),
        (bits("0110", e()), vec![S, S], bits("10", e()), bits("01", var(9))),
        (bits("0", f0()), vec![S], f0(), bits("0", var(9))),
        (bits("0", f0()), vec![S, A], v3(), bits("0", call(0, var(9), var(4)))),
        (bits("0", f0()), vec![S, B], var(4), bits("0", call(0, var(3), var(9)))),
        (bits("0", e()), vec![S], e(), bits("0", var(9))),
        (f0(), vec![], f0(), var(9)),
    ] {
        let (t, part, new, replaced) = (s.add(&t), s.add(&part), s.var(9), s.add(&replaced));
        assert_eq!(s.at(t, &path), Some(part), "{path:?}");
        assert_eq!(s.replace_at(t, &path, new), Some(replaced), "{path:?}");
    }
    let (literal, new) = (s.add(&bits("0110", e())), s.var(9));
    assert_eq!(s.at(literal, &[A]), None);
    assert_eq!(s.replace_at(literal, &[S, B], new), None);
}

/// Checks that substituting `bindings` in `t` gives `expected`.
fn substitutes(t: Term, bindings: &[(u32, Term)], expected: Term) {
    let mut s = Store::default();
    let bindings: Subst = bindings.iter().map(|(x, u)| (*x, s.add(u))).collect();
    let (t, expected) = (s.add(&t), s.add(&expected));
    assert_eq!(s.subst(t, &bindings), expected);
}

#[test]
fn substitution_is_simultaneous() {
    let swap = [(0, var(1)), (1, var(0))];
    substitutes(call(0, var(0), var(1)), &swap, call(0, var(1), var(0)));
    substitutes(call(0, var(0), var(7)), &swap, call(0, var(1), var(7)));
    // Bits are written together after substitution.
    substitutes(bits("1", var(0)), &[(0, bits("0", var(5)))], bits("10", var(5)));
    substitutes(bits("1", var(0)), &[(0, bits("0110", e()))], bits("10110", e()));
}

/// The bindings, if any, under which `p` is identical to `t`.
fn matches(p: Term, t: Term, expected: Option<&[(u32, Term)]>) {
    let mut s = Store::default();
    let expected = expected.map(|b| b.iter().map(|(x, u)| (*x, s.add(u))).collect::<Subst>());
    let (p, t) = (s.add(&p), s.add(&t));
    assert_eq!(s.pattern_match(p, t), expected);
}

#[test]
fn matching() {
    let zero = || bits("0", e());
    matches(bits("0", var(0)), bits("0110", e()), Some(&[(0, bits("110", e()))]));
    matches(bits("0", var(0)), zero(), Some(&[(0, e())]));
    matches(bits("0", var(0)), bits("1", e()), None);
    matches(bits("0", var(0)), e(), None);
    // The term's variables are not the pattern's.
    matches(bits("0", var(0)), var(0), None);
    matches(call(0, var(0), var(1)), call(0, var(1), zero()), Some(&[(0, var(1)), (1, zero())]));
    // A repeated variable must match identical terms.
    matches(call(0, var(0), var(0)), call(0, zero(), zero()), Some(&[(0, zero())]));
    matches(call(0, var(0), var(0)), call(0, bits("1", e()), zero()), None);
    matches(call(0, var(0), zero()), call(0, e(), bits("1", e())), None);
    matches(call(0, var(0), e()), call(1, e(), e()), None);
}

/// `f0 t t`, nested `n` deep around `t`: 2^n copies of `t` as a tree.
fn doubled(s: &mut Store, t: Id, n: usize) -> Id {
    (0..n).fold(t, |t, _| s.call(0, t, t))
}

#[test]
fn shared_subterms_are_visited_once() {
    let mut s = Store::default();
    let (v0, v1) = (s.var(0), s.var(1));
    let (p, t) = (doubled(&mut s, v0, 200), doubled(&mut s, v1, 200));
    assert_eq!(s.subst(p, &Subst::from_iter([(0, v1)])), t);
    assert_eq!(s.pattern_match(p, t), Some(Subst::from_iter([(0, v1)])));
    assert!(s.all(t, |_| true));
    // Stuck on `v1` throughout, so already normal.
    assert_eq!(normalize(&mut s, &[[v1, v0, v0]], &mut Memo::default(), t), t);
}

#[test]
fn long_runs_of_bits_need_no_stack() {
    let mut s = Store::default();
    let n = 200_000;
    let (long, v0, e) = (vec![true; n], s.var(0), s.e());
    let open = s.add(&Term { bits: long.clone(), ..var(0) });
    let closed = s.add(&Term::literal(long));
    let path = vec![Step::S; n];
    assert_eq!(s.subst(open, &Subst::from_iter([(0, e)])), closed);
    assert_eq!(s.pattern_match(open, closed), Some(Subst::from_iter([(0, e)])));
    assert_eq!(s.at(open, &path), Some(v0));
    assert_eq!(s.replace_at(open, &path, e), Some(closed));
    assert_eq!(normalize(&mut s, &[], &mut Memo::default(), open), open);
}
