//! What a program claims, and whether another one proves it.

mod common;

use bloop::{Runner, encode, read_text};
use bloop_raw_text::{LAYER, claims, definitions, parse, spell, verify};
use common::Rng;

const ASSOCIATIVE: &str = include_str!("examples/append_associative.txt");
const REVERSE_TWICE: &str = include_str!("examples/reverse_twice.txt");

#[test]
fn claims_leave_out_the_proof() {
    let claimed = |text: &str| spell(&encode(&claims(&parse(text).unwrap()))).unwrap();
    assert_eq!(
        claimed(ASSOCIATIVE),
        "define v1 0.f0 v0 v1 1.f0 v0 v1\nqed t0 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2\n"
    );
    assert_eq!(claimed(""), "");
    assert_eq!(claimed("rewrite e B\n"), "");
    // Every form of what a `qed` cites, and terms with every kind of atom.
    for cited in ["t0", "t12", "f3@e", "f3@0", "f205@1"] {
        let text = format!("qed {cited} 01.f7 v0 e 10.v12\n");
        assert_eq!(claimed(&text), "qed t0 01.f7 v0 e 10.v12\n");
    }
}

#[test]
fn a_program_is_checked_against_claims_in_raw_text() {
    let program = parse(ASSOCIATIVE).unwrap();
    let source = spell(&encode(&claims(&program))).unwrap();
    // A source may have only the claims, or its own proof as well.
    assert_eq!(verify(&source, program.clone()), Ok(1));
    assert_eq!(verify(ASSOCIATIVE, program.clone()), Ok(1));
    // The claims themselves don't prove anything.
    assert!(verify(&source, claims(&program)).is_err());
    assert!(verify(REVERSE_TWICE, program.clone()).is_err());
    let stronger = source.replace("f0 v0 f0 v1 v2\n", "f0 v1 f0 v0 v2\n");
    assert_ne!(stronger, source);
    let error = verify(&stronger, program).unwrap_err();
    assert!(error.contains("doesn't state claim 0"), "{error}");
}

#[test]
fn a_text_is_read_the_same_whole_or_by_lines() {
    // `verify` reads it whole, and `parse` by lines, which nothing is promised about.
    let mut bloop = Runner::new(&definitions()).unwrap();
    let mut rng = Rng(0xc1a1_3355);
    let random = |_| spell(&encode(&rng.program(6))).unwrap();
    let texts = ["", "define e e e\n", ASSOCIATIVE, REVERSE_TWICE].map(String::from);
    for text in texts.into_iter().chain((0..100).map(random)) {
        let (bits, program) = read_text(&mut bloop, LAYER, text.as_bytes()).unwrap();
        assert_eq!(program, parse(&text).unwrap());
        assert_eq!(bits, encode(&program));
    }
}
