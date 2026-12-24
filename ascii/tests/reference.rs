//! The reference printer and parser for canonical ASCII.

mod common;

use bloop::{Command, Fact, Term, check_bits, decode, encode};
use bloop_ascii::{parse, print};
use common::Rng;
use std::rc::Rc;

/// Examples from the design doc, in canonical ASCII.
const EXAMPLES: [&str; 4] = [
    include_str!("examples/append_associative.txt"),
    include_str!("examples/reverse_twice.txt"),
    include_str!("examples/addition.txt"),
    include_str!("examples/basic_definitions.txt"),
];

#[test]
fn doc_examples_parse_check_and_print_back() {
    for text in EXAMPLES {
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
