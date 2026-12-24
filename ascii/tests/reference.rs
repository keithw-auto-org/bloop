//! The reference printer and parser for canonical ASCII.

mod common;

use bloop::{Command, Fact, Term, check_bits, decode, encode};
use bloop_ascii::{parse, print};
use common::Rng;
use std::rc::Rc;

/// The worked examples from the design doc, in canonical ASCII.
const APPEND_ASSOCIATIVE: &str = "\
define v1 0.f0 v0 v1 1.f0 v0 v1
rewrite f0 f0 e v1 v2 B
rewrite f0 f0 0.v0 v1 v2 B
rewrite f0 f0 1.v0 v1 v2 B
induct f0 f0 v1 v2 f0 f0 v0 v1 v2 t0 t1 t2
rewrite f0 f0 v0 v1 v2 B t3
qed t4 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2
";

const REVERSE_TWICE: &str = "\
define v1 f0 v0 0.v1 f0 v0 1.v1
define f0 v1 e f1 v0 0.v1 f1 v0 1.v1
rewrite f0 f0 e v1 e BA f0@e
rewrite f0 f0 0.v0 v1 e BA f0@0
rewrite f0 f0 1.v0 v1 e BA f0@1
induct f1 v1 f0 f0 v0 v1 e t0 t1 t2
rewrite f0 0.v1 v0 A f0@0
rewrite f0 1.v1 v0 A f0@1
induct f1 v1 f0 v1 v0 f0 v1 e t4 t5
rewrite t6 A t3
qed t7 f0 f0 v0 v1 e f0 v1 v0
rewrite f0 f0 v0 e e B t7
rewrite t8 B f0@e
qed t9 f0 f0 v0 e e v0
";

const BASIC_DEFINITIONS_AND_NOT_NOT: &str = "\
define 1 e e
define e v1 v1
define e v0 v0
define e 1 e
define e e 1
define v1 0.f5 v0 v1 1.f5 v0 v1
define f0 v1 e f1 f3 v1 e f6 v0 f2 v1 e f1 f4 v1 e f6 v0 f2 v1 e
define 1 1.v0 0.f7 v0 e
rewrite f0 f0 e e e B
rewrite f0 f0 0.v0 e e B
rewrite f0 f0 1.v0 e e B
induct f1 1 f0 f0 v0 e e t0 t1 t2
rewrite f0 f0 v0 e e B t3
qed t4 f0 f0 v0 e e f1 v0 1
";

#[test]
fn doc_examples_parse_check_and_print_back() {
    for text in [APPEND_ASSOCIATIVE, REVERSE_TWICE, BASIC_DEFINITIONS_AND_NOT_NOT] {
        let commands = parse(text).unwrap();
        check_bits(&encode(&commands)).unwrap();
        assert_eq!(print(&commands).unwrap(), text);
    }
}

#[test]
fn empty_program() {
    assert_eq!(print(&[]).unwrap(), "");
    assert_eq!(parse("").unwrap(), vec![]);
}

#[test]
fn non_canonical_text_is_rejected() {
    let line = "define v1 0.f0 v0 v1 1.f0 v0 v1";
    for bad in [
        line.to_string(),                       // no final line feed
        format!("{line}\n\n"),                  // an extra line feed
        format!("{line} \n"),                   // trailing space
        format!(" {line}\n"),                   // leading space
        line.replace(" 0.f0", "  0.f0") + "\n", // two spaces
        line.replace("v1 ", "v01 ") + "\n",     // leading zero
        "define 0e e e\n".into(),               // e after bits
        "define 0.e e e\n".into(),              // dot before e
        "define .v1 e e\n".into(),              // dot without bits
        "define e e\n".into(),                  // too few terms
        "define e e e e\n".into(),              // too many terms
        "define\te e e\n".into(),               // a tab
        "define e e e ; comment\n".into(),      // a comment
        "rewrite e B f0@2\n".into(),            // no such case
        "rewrite e AX\n".into(),                // not a path
        "qed t0 v4294967296 e\n".into(),        // beyond u32, as in the checker
        "Define e e e\n".into(),                // not a keyword
    ] {
        assert!(parse(&bad).is_err(), "accepted {bad:?}");
    }
}

#[test]
fn only_an_empty_path_has_no_canonical_form() {
    let e = Rc::new(Term::E);
    let empty_path = Command::Rewrite(Fact::Term(e.clone()), vec![], None);
    assert!(print(&[empty_path]).is_err());
    let big = Command::Define([Rc::new(Term::Var(u32::MAX)), e.clone(), e]);
    let text = print(&[big.clone()]).unwrap();
    assert_eq!(text, "define v4294967295 e e\n");
    assert_eq!(parse(&text).unwrap(), vec![big]);
}

#[test]
fn random_programs_round_trip() {
    let mut rng = Rng(0x5eed_b100);
    for _ in 0..2000 {
        let commands = rng.program(5);
        let text = print(&commands).unwrap();
        assert_eq!(parse(&text).unwrap(), commands, "{text}");
        assert_eq!(print(&parse(&text).unwrap()).unwrap(), text);
        assert_eq!(decode(&encode(&commands)).unwrap(), commands);
    }
}
