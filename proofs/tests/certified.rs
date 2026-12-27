//! Canonical ASCII as a layer that is proved right, and what it verifies.

use bloop::{Certified, Command, Layer, Wrong};
use bloop_ascii::{functions as f, parse};
use bloop_proofs::{canonical, certified_ascii, meaning};

const ASSOCIATIVE: &str = include_str!("../../ascii/tests/examples/append_associative.txt");

#[test]
fn claims_are_verified_by_a_layer_that_is_proved_right() {
    let mut ascii = certified_ascii().unwrap();
    let program = || parse(ASSOCIATIVE).unwrap();
    let claims = "define v1 0.f0 v0 v1 1.f0 v0 v1\nqed t0 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2\n";
    let claimed = ascii.verify(claims.as_bytes(), program()).unwrap();
    assert_eq!(claimed, parse(claims).unwrap());
    // Something else, which happens to be false.
    let wrong = claims.replace("f0 v0 f0 v1 v2", "f0 v0 f0 v2 v1");
    assert!(ascii.verify(wrong.as_bytes(), program()).is_err());
    // Not canonical, or not text at all.
    let spaced = claims.replace("qed ", "qed  ");
    assert!(matches!(ascii.verify(spaced.as_bytes(), program()), Err(Wrong::Line(1))));
    assert!(ascii.verify(&[0, 255, 10], program()).is_err());
}

/// Whether a layer with these functions, and these proofs, is accepted.
fn is_accepted(change: impl Fn(&mut Layer), proofs: [Vec<Command>; 2]) -> bool {
    let definitions: Vec<Command> = {
        let mut claims = meaning::claims();
        claims.retain(|command| matches!(command, Command::Define(_)));
        claims
    };
    let filter = definitions.len() as u32 - 1;
    let mut layer = Layer {
        tail: f::TAIL,
        append: f::APPEND,
        and: f::AND,
        nul_free: f::NUL_FREE,
        print: f::PRINT,
        parse: f::PARSE,
        meaning: f::MEANING,
        filter,
    };
    change(&mut layer);
    let [text, meaning] = proofs;
    Certified::new(layer, bloop_ascii::parser_definitions(), definitions, text, meaning).is_ok()
}

#[test]
fn only_the_right_functions_and_proofs_make_a_layer() {
    let proofs = || [canonical::prove(), meaning::prove()];
    assert!(is_accepted(|_| {}, proofs()));
    // Other functions, for which nothing like that is proved.
    assert!(!is_accepted(|layer| layer.parse = f::READ, proofs()));
    assert!(!is_accepted(|layer| layer.meaning = f::TAIL, proofs()));
    assert!(!is_accepted(|layer| layer.filter -= 1, proofs()));
    assert!(!is_accepted(|layer| layer.print = f::PARSE, proofs()));
    assert!(!is_accepted(|layer| layer.and = f::APPEND, proofs()));
    assert!(!is_accepted(|layer| layer.tail = 1_000_000, proofs()));
    // Proofs that are missing a statement, or are in the wrong order.
    let [mut text, meaning] = proofs();
    text.retain(|command| !matches!(command, Command::Qed(..)));
    assert!(!is_accepted(|_| {}, [text, meaning]));
    let [text, meaning] = proofs();
    assert!(!is_accepted(|_| {}, [meaning, text]));
}
