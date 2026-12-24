//! Unit tests of the checker's term operations and of `encode`. Tests that
//! check whole programs, written in canonical ASCII, are in the `ascii` crate.

mod encode;

use crate::term::{at, bit, call, e, pattern_match, subst, var};
use crate::{Command, Step, Term, decode};
use std::rc::Rc;

/// Bits, then `rest`.
fn bits(bits: &str, rest: Rc<Term>) -> Rc<Term> {
    bits.bytes().rev().fold(rest, |t, b| bit(b == b'1', t))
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
fn paths() {
    use Step::{A, S};
    let v3 = || var(3);
    let f0 = || call(0, var(3), var(4));
    for (t, p, part) in [
        (bits("01", v3()), vec![S], bits("1", v3())),
        (bits("01", v3()), vec![S, S], v3()),
        (bits("0110", e()), vec![S, S], bits("10", e())),
        (bits("0", f0()), vec![S], f0()),
        (bits("0", f0()), vec![S, A], v3()),
        (bits("0110", e()), vec![S], bits("110", e())),
        (bits("0", e()), vec![S], e()),
    ] {
        assert_eq!(at(&t, &p), Some(&part), "{t:?} at {p:?}");
    }
    assert_eq!(at(&bits("0110", e()), &[A]), None);
}

#[test]
fn substitution_is_simultaneous() {
    let s = [(0, var(1)), (1, var(2))];
    assert_eq!(subst(&call(0, var(0), var(1)), &s), call(0, var(1), var(2)));
    // Bits are written together after substitution.
    let one_v0 = bits("1", var(0));
    assert_eq!(subst(&one_v0, &[(0, bits("0", var(5)))]), bits("10", var(5)));
    assert_eq!(subst(&one_v0, &[(0, bits("0110", e()))]), bits("10110", e()));
}

#[test]
fn matching_reads_bits_one_at_a_time() {
    assert_eq!(
        pattern_match(&bits("0", var(0)), &bits("0110", e())),
        Some(vec![(0, bits("110", e()))])
    );
    let f0 = call(0, var(0), var(0));
    assert_eq!(pattern_match(&f0, &call(0, bits("1", e()), bits("0", e()))), None);
}
