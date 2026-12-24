//! The examples from the design doc, written in canonical ASCII and converted
//! to the binary format by the unofficial test assembler in `asm`.

mod asm;
mod encode;

use crate::term::{at, pattern_match, subst, var};
use crate::{Command, check_bits, decode};
use asm::{path, program, term, to_bits};

fn accepts(src: &str) {
    if let Err(e) = check_bits(&program(src)) {
        panic!("rejected: {e}\n{src}");
    }
}

fn rejects(src: &str) {
    assert!(check_bits(&program(src)).is_err(), "accepted:\n{src}");
}

pub(crate) const APPEND_ASSOCIATIVE: &str = "
define v1  0.f0 v0 v1  1.f0 v0 v1              ; f0: append

rewrite f0 f0 e v1 v2 B                        ; t0 : f0 f0 e v1 v2 = f0 v1 v2
rewrite f0 f0 0.v0 v1 v2 B                     ; t1 : f0 f0 0.v0 v1 v2 = 0.f0 f0 v0 v1 v2
rewrite f0 f0 1.v0 v1 v2 B                     ; t2 : f0 f0 1.v0 v1 v2 = 1.f0 f0 v0 v1 v2
induct f0 f0 v1 v2 f0 f0 v0 v1 v2 t0 t1 t2     ; t3 : f0 v0 f0 v1 v2 = f0 f0 v0 v1 v2
rewrite f0 f0 v0 v1 v2 B t3                    ; t4 : f0 f0 v0 v1 v2 = f0 v0 f0 v1 v2
qed t4 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2
";

pub(crate) const REVERSE_TWICE: &str = "
define v1  f0 v0 0.v1  f0 v0 1.v1            ; f0: reverse x onto p
define f0 v1 e  f1 v0 0.v1  f1 v0 1.v1       ; f1: reverse x onto p, then reverse the result

rewrite f0 f0 e v1 e BA f0@e                 ; t0 : f0 f0 e v1 e = f0 v1 e
rewrite f0 f0 0.v0 v1 e BA f0@0              ; t1 : f0 f0 0.v0 v1 e = f0 f0 v0 0.v1 e
rewrite f0 f0 1.v0 v1 e BA f0@1              ; t2 : f0 f0 1.v0 v1 e = f0 f0 v0 1.v1 e
induct f1 v1 f0 f0 v0 v1 e t0 t1 t2          ; t3 : f1 v0 v1 = f0 f0 v0 v1 e
rewrite f0 0.v1 v0 A f0@0                    ; t4 : f0 v1 0.v0 = f0 0.v1 v0
rewrite f0 1.v1 v0 A f0@1                    ; t5 : f0 v1 1.v0 = f0 1.v1 v0
induct f1 v1 f0 v1 v0 f0 v1 e t4 t5          ; t6 : f1 v0 v1 = f0 v1 v0
rewrite t6 A t3                              ; t7 : f0 f0 v0 v1 e = f0 v1 v0
qed t7 f0 f0 v0 v1 e f0 v1 v0
rewrite f0 f0 v0 e e B t7                    ; t8 : f0 f0 v0 e e = f0 e v0
rewrite t8 B f0@e                            ; t9 : f0 f0 v0 e e = v0
qed t9 f0 f0 v0 e e v0
";

const ADDITION: &str = "
define e  v0  v0                                   ; f0: tail
define 1  1.v0  0.f1 v0 e                          ; f1: successor
define 0.v1  0.v1  1.v1                            ; f2: lead
define v1  f2 v1 f3 v0 f0 v1 e  f1 f2 v1 f3 v0 f0 v1 e e   ; f3: add
";

pub(crate) const BASIC_DEFINITIONS: &str = "
define 1  e  e                             ; f0  not
define e  v1  v1                           ; f1  and
define e  v0  v0                           ; f2  tail
define e  1  e                             ; f3  starts with 0
define e  e  1                             ; f4  starts with 1
define v1  0.f5 v0 v1  1.f5 v0 v1          ; f5  append
define f0 v1 e                             ; f6  equal
       f1 f3 v1 e f6 v0 f2 v1 e
       f1 f4 v1 e f6 v0 f2 v1 e
define 1  1.v0  0.f7 v0 e                  ; f7  successor
";

pub(crate) const NOT_NOT: &str = "
rewrite f0 f0 e e e B                          ; t0 :  f0 f0 e e e = e
rewrite f0 f0 0.v0 e e B                       ; t1 :  f0 f0 0.v0 e e = 1
rewrite f0 f0 1.v0 e e B                       ; t2 :  f0 f0 1.v0 e e = 1
induct f1 1 f0 f0 v0 e e t0 t1 t2              ; t3 :  f1 v0 1 = f0 f0 v0 e e
rewrite f0 f0 v0 e e B t3                      ; t4 :  f0 f0 v0 e e = f1 v0 1
qed t4 f0 f0 v0 e e f1 v0 1
";

const APPEND_EMPTY: &str = "
define e  0.f8 v0 v1  1.f8 v0 v1               ; f8: identity on the first argument

rewrite f5 e e B f5@e                          ; t5  :  f5 e e = e
rewrite f5 0.v0 e B f5@0                       ; t6  :  f5 0.v0 e = 0.f5 v0 e
rewrite f5 1.v0 e B f5@1                       ; t7  :  f5 1.v0 e = 1.f5 v0 e
induct f8 v1 f5 v0 e t5 t6 t7                  ; t8  :  f8 v0 v1 = f5 v0 e
induct f8 v1 v0 e 0.v0 1.v0                    ; t9  :  f8 v0 v1 = v0
rewrite t9 A t8                                ; t10 :  f5 v0 e = v0
qed t10 f5 v0 e v0
";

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
    accepts(&format!(
        "{ADDITION}\nrewrite f3 001 101 B\nqed t0 f3 001 101 1001"
    ));
}

#[test]
fn qed_compares_terms_exactly() {
    // `10010` also denotes 9, but `add` returns the canonical `1001`.
    rejects(&format!(
        "{ADDITION}\nrewrite f3 001 101 B\nqed t0 f3 001 101 10010"
    ));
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
    let bits = program("define v1 0.f0 v0 v1 1.f0 v0 v1");
    assert_eq!(bits, to_bits(doc));
    assert_eq!(bits.len(), 35);
    let [Command::Define([base, step0, step1])] = &decode(&bits).unwrap()[..] else {
        panic!()
    };
    assert_eq!(
        (base, step0, step1),
        (&term("v1"), &term("0.f0 v0 v1"), &term("1.f0 v0 v1"))
    );
}

#[test]
fn leftover_variables_map_to_themselves() {
    accepts("define e v0 v0\nrewrite f0 0.v0 e A f0@0\nqed t0 v0 f0 0.v0 e");
}

#[test]
fn normalization_examples() {
    let append = "define v1 0.f0 v0 v1 1.f0 v0 v1\n";
    accepts(&format!(
        "{append}rewrite f0 f0 0.v0 v1 v2 B\nqed t0 f0 f0 0.v0 v1 v2 0.f0 f0 v0 v1 v2"
    ));
    accepts(&format!("{append}rewrite f0 01 10 B\nqed t0 f0 01 10 0110"));
    // The successor of 6 is 7, least significant bit first.
    accepts(&format!(
        "{BASIC_DEFINITIONS}rewrite f7 0110 e B\nqed t0 f7 0110 e 1110"
    ));
}

#[test]
fn conditional_pattern() {
    // `f5 f1 c x f1 f0 c e y` is “if c then x else y”, here with x = 0110 and y = 01.
    for (c, result) in [("1", "0110"), ("0", "0110"), ("e", "01")] {
        let cond = format!("f5 f1 {c} 0110 f1 f0 {c} e 01");
        accepts(&format!(
            "{BASIC_DEFINITIONS}rewrite {cond} B\nqed t0 {cond} {result}"
        ));
    }
}

#[test]
fn paths() {
    for (t, p, part) in [
        ("01.v3", "S", "1.v3"),
        ("01.v3", "SS", "v3"),
        ("0110", "SS", "10"),
        ("0.f0 v3 v4", "S", "f0 v3 v4"),
        ("0.f0 v3 v4", "SA", "v3"),
        ("0110", "S", "110"),
        ("0", "S", "e"),
    ] {
        assert_eq!(at(&term(t), &path(p)), Some(&term(part)), "{t} at {p}");
    }
    assert_eq!(at(&term("0110"), &path("A")), None);
}

#[test]
fn substitution_is_simultaneous() {
    let s = [(0, var(1)), (1, var(2))];
    assert_eq!(subst(&term("f0 v0 v1"), &s), term("f0 v1 v2"));
    // Bits are written together after substitution.
    assert_eq!(subst(&term("1.v0"), &[(0, term("0.v5"))]), term("10.v5"));
    assert_eq!(subst(&term("1.v0"), &[(0, term("0110"))]), term("10110"));
}

#[test]
fn matching_reads_bits_one_at_a_time() {
    assert_eq!(
        pattern_match(&term("0.v0"), &term("0110")),
        Some(vec![(0, term("110"))])
    );
    assert_eq!(pattern_match(&term("f0 v0 v0"), &term("f0 1 0")), None);
}

// Rejections.

#[test]
fn unguarded_recursion_is_rejected() {
    // “f of a string is 1 followed by f of that same string”
    rejects("define e 1.f0 0.v0 v1 1.f0 1.v0 v1");
    rejects("define e 1.f0 0.v0 v1 1.f0 v0 v1");
    rejects("define f0 e e  e  e"); // base calls itself
}

#[test]
fn definitions_use_only_their_variables() {
    rejects("define v0 e e");
    rejects("define e v2 e");
    rejects("define e e f1 e e");
}

#[test]
fn references_must_exist() {
    rejects("rewrite f0 e e A");
    rejects("define e v0 v0\nrewrite f0 e e A f1@e");
    rejects("define e v0 v0\nrewrite f0 e e A t0");
    rejects("define e v0 v0\nqed f0@e f0 e v1 e\nqed t0 e e");
}

#[test]
fn bad_rewrites_are_rejected() {
    let tail = "define e v0 v0\n";
    rejects(&format!("{tail}rewrite f0 e e S"));
    rejects(&format!("{tail}rewrite f0 e e AS"));
    // `f0@e` is `f0 e v1 = e`, and neither side matches `f0 1 e`.
    rejects(&format!("{tail}rewrite f0 1 e A f0@e"));
    // A side that is a bare variable matches anything, as “Direction” notes.
    accepts(&format!(
        "{tail}rewrite f0 1 e A f0@0\nqed t0 f0 0.f0 1 e v1 f0 1 e"
    ));
}

#[test]
fn bad_inductions_are_rejected() {
    // The cases in the wrong order.
    rejects(&APPEND_ASSOCIATIVE.replace("t0 t1 t2", "t0 t2 t1"));
    // Reverse changes its parameter, so P must be v1.
    rejects("define v1 f0 v0 0.v1 f0 v0 1.v1\ninduct f0 e e e e e");
}

#[test]
fn qed_checks_order() {
    rejects(&APPEND_ASSOCIATIVE.replace(
        "qed t4 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2",
        "qed t4 f0 v0 f0 v1 v2 f0 f0 v0 v1 v2",
    ));
}
