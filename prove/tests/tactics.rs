//! The tactics, on a small library: append, `and`, and reversing.

use bloop::{Command, Term, check_bits, encode};
use bloop_raw_text::parse;
use bloop_prove::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

const APPEND: u32 = 0;
const AND: u32 = 1;
const REVERSE: u32 = 2;
const LIBRARY: &str = "\
define v1 0.f0 v0 v1 1.f0 v0 v1
define e v1 v1
define e f0 f2 v0 e 0 f0 f2 v0 e 1
";

fn append(a: &Term, b: &Term) -> Term {
    call(APPEND, a, b)
}

fn prover() -> Prover {
    Prover::new(parse(LIBRARY).unwrap())
}

/// Adds the rules for appending e, and for grouping to the right.
fn append_rules(p: &mut Prover) {
    let t = p.induct(APPEND, &E, &V0, &[]);
    p.rule(t);
    let t = p.induct(APPEND, &append(&V1, &V2), &append(&append(&V0, &V1), &V2), &[]);
    p.rule_back(&t);
}

/// Finishes a proof of `t`, and checks it from scratch.
fn finish(mut p: Prover, t: &Thm) -> Proof {
    p.qed(t);
    let proof = p.finish(3);
    check_bits(&encode(&proof.program)).unwrap();
    proof
}

#[test]
fn induction_and_rules() {
    // Reversing an append: reverse (a ++ b) = reverse b ++ reverse a.
    let mut p = prover();
    append_rules(&mut p);
    let reverse = |t: &Term| one(REVERSE, t);
    let f = p.define(|f| {
        let rest = call(f, &V0, &V1);
        [reverse(&V1), append(&rest, &lit("0", &E)), append(&rest, &lit("1", &E))]
    });
    let (l, r) = (reverse(&append(&V0, &V1)), append(&reverse(&V1), &reverse(&V0)));
    let t = p.both(f, &V1, &l, &r, &[]);
    assert_eq!((&*t.l, &*t.r), (&l, &r));
    finish(p, &t);
}

#[test]
fn equations_from_equations() {
    let mut p = prover();
    let t = p.induct(APPEND, &E, &V0, &[]);
    // At another term, and inside one, in two places.
    let (one_v1, hole) = (lit("1", &V1), append(&HOLE, &lit("0", &HOLE)));
    let at = p.inst(&t, &[(0, one_v1.clone())]);
    assert_eq!(*at.r, one_v1);
    let inside = p.within(&hole, &at);
    assert_eq!(*inside.l, subst(&hole, &[(9, (*at.l).clone())]));
    assert_eq!(*inside.r, subst(&hole, &[(9, one_v1)]));
    let back = p.sym(&inside);
    let same = p.trans(&inside, &back);
    assert_eq!(same.l, same.r);
    finish(p, &inside);
}

#[test]
fn cases_by_definition() {
    // and v0 (and v0 v1) = and v0 v1, by cases on v0.
    let mut p = prover();
    let once = call(AND, &V0, &V1);
    let t = p.prove(&call(AND, &V0, &once), &once, &[(0, 1)]);
    finish(p, &t);
}

#[test]
fn nothing_unneeded_is_kept() {
    let mut p = prover();
    let unused = p.define(|_| [V1, V1, V1]);
    let used = p.define(|_| [E, V0, V0]);
    append_rules(&mut p);
    let t = p.simp(&one(used, &lit("011", &V0)));
    // Asking for the same things again adds nothing.
    assert_eq!(p.define(|_| [E, V0, V0]), used);
    assert_eq!(p.simp(&one(used, &lit("011", &V0))).n, t.n);
    let proof = finish(p, &t);
    assert_eq!(proof.function(APPEND), Some(APPEND));
    assert_eq!(proof.function(unused), None);
    assert_eq!(proof.function(used), Some(3));
    assert_eq!(proof.function(u32::MAX), None);
    assert_eq!(proof.program.len(), 3 + 1 + 1 + 1, "the library, `used`, a theorem, and a qed");
    assert!(matches!(proof.program.last(), Some(Command::Qed(..))));
}

#[test]
fn tables() {
    let mut p = prover();
    let rows = [("00".into(), lit("1", &V0)), ("01".into(), V1), ("1".into(), E)];
    let f = p.table(&rows, &lit("111", &E));
    for (x, y) in [("001", "11"), ("010", "0"), ("10", ""), ("0", "111"), ("", "111")] {
        let t = p.simp(&call(f, &lit(x, &E), &lit("0", &E)));
        assert_eq!(*t.r, lit(y, &E), "{x}");
    }
}

#[test]
fn false_things_are_not_proved() {
    let refuses = |l: Term, r: Term, splits: &Splits| {
        let mut p = prover();
        append_rules(&mut p);
        let proved = catch_unwind(AssertUnwindSafe(|| p.prove(&l, &r, splits)));
        assert!(proved.is_err(), "proved {} = {}", show(&l), show(&r));
    };
    refuses(lit("0", &E), E, &[]);
    refuses(V0, E, &[(0, 3)]);
    refuses(append(&V0, &V1), append(&V1, &V0), &[(0, 2), (1, 2)]);
    refuses(call(AND, &V0, &V1), V1, &[(0, 1)]);
}

#[test]
#[should_panic(expected = "invalid bit")]
fn literal_rejects_a_typo() {
    lit("10x", &V0);
}

#[test]
#[should_panic(expected = "a rule must start with a call")]
fn rule_rejects_a_variable_on_the_left() {
    let mut p = prover();
    let t = p.induct(APPEND, &E, &V0, &[]);
    p.rule_back(&t);
}

#[test]
#[should_panic(expected = "a rule must start with a call")]
fn rule_rejects_a_prefixed_call() {
    let mut p = prover();
    let t = p.induct(APPEND, &E, &V0, &[]);
    let prefixed = p.within(&lit("1", &HOLE), &t);
    p.rule(prefixed);
}
