//! The checker, on the design doc's examples and on programs it must
//! reject. Every program is canonical ASCII, read with `certify`, so the
//! Bloop printer confirms what each test means.

use bloop_ascii::{certify, check};

const APPEND_ASSOCIATIVE: &str = include_str!("examples/append_associative.txt");
const REVERSE_TWICE: &str = include_str!("examples/reverse_twice.txt");
const ADDITION: &str = include_str!("examples/addition.txt");
const BASIC_DEFINITIONS: &str = include_str!("examples/basic_definitions.txt");
const NOT_NOT: &str = include_str!("examples/not_not_proof.txt");
const APPEND_EMPTY: &str = include_str!("examples/append_empty_proof.txt");

fn accepts(src: &str) {
    if let Err(e) = check(src) {
        panic!("rejected: {e}\n{src}");
    }
}

/// The program is canonical ASCII, but the checker rejects it.
fn rejects(src: &str) {
    certify(src).unwrap_or_else(|e| panic!("not canonical: {e}\n{src}"));
    assert!(check(src).is_err(), "accepted:\n{src}");
}

// Worked examples.

#[test]
fn append_is_associative() {
    accepts(APPEND_ASSOCIATIVE);
}

#[test]
fn reversing_twice() {
    accepts(REVERSE_TWICE);
}

#[test]
fn four_plus_five() {
    accepts(&format!("{ADDITION}rewrite f3 001 101 B\nqed t0 f3 001 101 1001\n"));
}

#[test]
fn qed_compares_terms_exactly() {
    // `10010` also denotes 9, but `add` returns the canonical `1001`.
    rejects(&format!("{ADDITION}rewrite f3 001 101 B\nqed t0 f3 001 101 10010\n"));
}

#[test]
fn basic_definitions_and_two_short_proofs() {
    accepts(BASIC_DEFINITIONS);
    accepts(&format!("{BASIC_DEFINITIONS}{NOT_NOT}"));
    accepts(&format!("{BASIC_DEFINITIONS}{NOT_NOT}{APPEND_EMPTY}"));
}

// Smaller examples from the text.

#[test]
fn append_encoding_is_35_bits() {
    let doc = "00  10 110  01 0 11 0 10 0 10 110  01 1 11 0 10 0 10 110";
    let doc: Vec<bool> = doc
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| b == b'1')
        .collect();
    let commands = certify("define v1 0.f0 v0 v1 1.f0 v0 v1\n").unwrap();
    assert_eq!(bloop::encode(&commands), doc);
    assert_eq!(doc.len(), 35);
}

#[test]
fn leftover_variables_map_to_themselves() {
    accepts("define e v0 v0\nrewrite f0 0.v0 e A f0@0\nqed t0 v0 f0 0.v0 e\n");
}

#[test]
fn normalization_examples() {
    let append = "define v1 0.f0 v0 v1 1.f0 v0 v1\n";
    accepts(&format!(
        "{append}rewrite f0 f0 0.v0 v1 v2 B\nqed t0 f0 f0 0.v0 v1 v2 0.f0 f0 v0 v1 v2\n"
    ));
    accepts(&format!("{append}rewrite f0 01 10 B\nqed t0 f0 01 10 0110\n"));
    // The successor of 6 is 7, least significant bit first.
    accepts(&format!("{BASIC_DEFINITIONS}rewrite f7 0110 e B\nqed t0 f7 0110 e 1110\n"));
}

#[test]
fn conditional_pattern() {
    // `f5 f1 c x f1 f0 c e y` is “if c then x else y”, here with x = 0110 and y = 01.
    for (c, result) in [("1", "0110"), ("0", "0110"), ("e", "01")] {
        let cond = format!("f5 f1 {c} 0110 f1 f0 {c} e 01");
        accepts(&format!("{BASIC_DEFINITIONS}rewrite {cond} B\nqed t0 {cond} {result}\n"));
    }
}

#[test]
fn normalization_with_variables() {
    // f1 is and, f2 tail, f5 append, and f7 successor.
    let cases = [
        // A second argument that the chosen body discards.
        ("f1 e f5 v0 v1", "e"),
        // A second argument that is needed, and is itself stuck.
        ("f1 1 f5 v0 v1", "f5 v0 v1"),
        // A stuck call, whose second argument is still normalized.
        ("f5 v0 f7 0110 e", "f5 v0 1110"),
        // A call stuck on a stuck call.
        ("f2 f5 v0 v1 e", "f2 f5 v0 v1 e"),
        // Leading bits combine with bits from a result.
        ("f5 01 0.v0", "010.v0"),
        // A variable bound to a variable, passed along unchanged.
        ("f5 0110 v1", "0110.v1"),
    ];
    for (term, normal) in cases {
        accepts(&format!("{BASIC_DEFINITIONS}rewrite {term} B\nqed t0 {term} {normal}\n"));
    }
}

#[test]
fn deep_recursion() {
    // Appending a long string recurses once per bit. The program is checked
    // directly, without certifying its text, since printing it would be slow.
    let bits: String = (0..100_000).map(|i| if i % 3 == 0 { '1' } else { '0' }).collect();
    let src = format!("{BASIC_DEFINITIONS}rewrite f5 {bits} e B\nqed t0 f5 {bits} e {bits}\n");
    let program = bloop::encode(&bloop_ascii::parse(&src).unwrap());
    bloop::check_bits(&program).unwrap();
}

// Rejections.

#[test]
fn unguarded_recursion_is_rejected() {
    // “f of a string is 1 followed by f of that same string”
    rejects("define e 1.f0 0.v0 v1 1.f0 1.v0 v1\n");
    rejects("define e 1.f0 0.v0 v1 1.f0 v0 v1\n");
    rejects("define f0 e e e e\n"); // base calls itself
}

#[test]
fn definitions_use_only_their_variables() {
    rejects("define v0 e e\n");
    rejects("define e v2 e\n");
    rejects("define e e f1 e e\n");
}

#[test]
fn references_must_exist() {
    rejects("rewrite f0 e e A\n");
    rejects("define e v0 v0\nrewrite f0 e e A f1@e\n");
    rejects("define e v0 v0\nrewrite f0 e e A t0\n");
    rejects("define e v0 v0\nqed f0@e f0 e v1 e\nqed t0 e e\n");
}

#[test]
fn bad_rewrites_are_rejected() {
    let tail = "define e v0 v0\n";
    rejects(&format!("{tail}rewrite f0 e e S\n"));
    rejects(&format!("{tail}rewrite f0 e e AS\n"));
    // `f0@e` is `f0 e v1 = e`, and neither side matches `f0 1 e`.
    rejects(&format!("{tail}rewrite f0 1 e A f0@e\n"));
    // A side that is a bare variable matches anything, as “Direction” notes.
    accepts(&format!("{tail}rewrite f0 1 e A f0@0\nqed t0 f0 0.f0 1 e v1 f0 1 e\n"));
}

#[test]
fn bad_inductions_are_rejected() {
    // The cases in the wrong order.
    rejects(&APPEND_ASSOCIATIVE.replace("t0 t1 t2", "t0 t2 t1"));
    // Reverse changes its parameter, so P must be v1.
    rejects("define v1 f0 v0 0.v1 f0 v0 1.v1\ninduct f0 e e e e e\n");
}

#[test]
fn induction_keeps_the_parameter_fixed() {
    // f0 returns its parameter on nonempty words. f1 returns the suffix.
    // With P = v0, the three equations of f1 would suffice to conclude
    // f0 v0 v0 = f1 v0 v1, which at v0 = 0 says 0 = e.
    rejects(concat!(
        "define e v1 v1\n",
        "define e v0 v0\n",
        "induct f0 v0 f1 v0 v1 f1@e f1@0 f1@1\n",
    ));

    // The restriction is on occurrences, even under leading bits.
    rejects(concat!(
        "define e v1 v1\n",
        "define e 1.v0 1.v0\n",
        "induct f0 1.v0 f1 v0 v1 f1@e f1@0 f1@1\n",
    ));
    // Other free variables can still occur in a fixed parameter.
    accepts("define v1 v1 v1\ninduct f0 1.v2 1.v2 1.v2 1.v2 1.v2\n");
}

#[test]
fn qed_checks_order() {
    rejects(&APPEND_ASSOCIATIVE.replace(
        "qed t4 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2",
        "qed t4 f0 v0 f0 v1 v2 f0 f0 v0 v1 v2",
    ));
}
