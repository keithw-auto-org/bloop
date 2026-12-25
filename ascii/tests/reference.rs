//! The parser for canonical ASCII, and the helper printer.

mod common;

use bloop::{Command, Term, check_bits, decode, encode};
use bloop_ascii::parse;
use common::{Rng, helper_printer::helper_print};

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
        assert_eq!(helper_print(&commands), text);
    }
}

#[test]
fn empty_program() {
    assert_eq!(helper_print(&[]), "");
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
        "define 0. e e\n".into(),               // nothing after a dot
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
fn the_largest_index() {
    let largest = vec![Command::Define([Term::var(u32::MAX), Term::e(), Term::e()])];
    let text = helper_print(&largest);
    assert_eq!(text, "define v4294967295 e e\n");
    assert_eq!(parse(&text).unwrap(), largest);
}

#[test]
fn random_programs_round_trip() {
    let mut rng = Rng(0x5eed_b100);
    for _ in 0..2000 {
        let commands = rng.program(5);
        let text = helper_print(&commands);
        assert_eq!(parse(&text).unwrap(), commands, "{text}");
        assert_eq!(helper_print(&parse(&text).unwrap()), text);
        assert_eq!(decode(&encode(&commands)).unwrap(), commands);
    }
}
