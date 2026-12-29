//! Canonical ASCII as a layer that is proved right, and what it verifies.

use bloop::{Command, Layer, ProvedLayer, SAME, Wrong, basics};
use bloop_ascii::{LAYER, definitions, functions as f, parse};
use bloop_proofs::{ascii, proved_ascii};

const ASSOCIATIVE: &str = include_str!("../../ascii/tests/examples/append_associative.txt");

#[test]
fn texts_are_verified_by_a_layer_that_is_proved_right() {
    let mut ascii = proved_ascii().unwrap();
    let program = || parse(ASSOCIATIVE).unwrap();
    let claims = "define v1 0.f0 v0 v1 1.f0 v0 v1\nqed t0 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2\n";
    // A text without a proof, or with one, which can also be checked by itself.
    assert_eq!(ascii.verify(claims.as_bytes(), program()).unwrap(), parse(claims).unwrap());
    assert_eq!(ascii.verify(ASSOCIATIVE.as_bytes(), program()).unwrap(), program());
    assert_eq!(ascii.check(ASSOCIATIVE.as_bytes()), Ok(()));
    assert!(matches!(ascii.check(claims.as_bytes()), Err(Wrong::Other(_))));
    // Something else, which happens to be false.
    let wrong = claims.replace("f0 v0 f0 v1 v2", "f0 v0 f0 v2 v1");
    assert!(matches!(ascii.verify(wrong.as_bytes(), program()), Err(Wrong::Other(_))));

    // Not canonical, or not text at all. The first looks like a very long number.
    let long = format!("define e e e\nqed {} e e\n", "1".repeat(5000));
    let not_texts = [claims.replace("qed ", "qed  "), claims.replace('\n', ""), long, "\0".into()];
    for text in not_texts.iter().map(|text| text.as_bytes()).chain([&[0, 255, 10][..]]) {
        assert_eq!(ascii.verify(text, program()), Err(Wrong::Text));
        assert_eq!(ascii.check(text), Err(Wrong::Text));
    }

    // The same from the bytes of a file.
    let bytes = bloop::pack(&bloop::encode(&program()));
    assert_eq!(ascii.verify_bytes(claims.as_bytes(), &bytes).unwrap(), parse(claims).unwrap());
    assert!(ascii.verify_bytes(claims.as_bytes(), &bytes[1..]).is_err());
    assert!(ascii.verify_bytes(claims.as_bytes(), &[]).is_err());

    // A claim about a function that is only defined after it isn't understood.
    let early = "qed t0 f0 e e e\ndefine e e e\n";
    let proof = "define e e e\nrewrite f0 e e B\nqed t0 f0 e e e\n";
    let Err(Wrong::Other(why)) = ascii.verify(early.as_bytes(), parse(proof).unwrap()) else {
        panic!("a claim came before what it is about");
    };
    assert!(why.contains("without a definition"), "{why}");
}

/// Whether a layer with other functions, or another proof, is accepted.
fn is_accepted(change: impl Fn(&mut Layer), proof: Vec<Command>) -> bool {
    let mut layer = LAYER;
    change(&mut layer);
    ProvedLayer::new(layer, definitions(), proof).is_ok()
}

#[test]
fn only_the_right_functions_and_proof_make_a_layer() {
    let made = ascii::prove();
    let proof = || made.clone();
    assert!(is_accepted(|_| {}, proof()));
    // Other functions, for which nothing like that is proved.
    assert!(!is_accepted(|layer| layer.parse = SAME, proof()));
    assert!(!is_accepted(|layer| layer.print = f::ASCII_PARSE, proof()));
    assert!(!is_accepted(|layer| layer.well_formed = SAME, proof()));
    assert!(!is_accepted(|layer| layer.lower = f::TAIL, proof()));
    assert!(!is_accepted(|layer| layer.canonicalize = f::TAIL, proof()));
    assert!(!is_accepted(|layer| layer.lift = f::TAIL, proof()));
    // Nothing has to be proved about `tokenize`, which says what a text is, but it has
    // to be there.
    assert!(is_accepted(|layer| layer.tokenize = f::TAIL, proof()));
    assert!(!is_accepted(|layer| layer.tokenize = 1_000_000, proof()));
    // A proof that is right, and only lacks one of the equations.
    for missing in 0..4 {
        let mut proof = proof();
        let mut n = 0..;
        proof.retain(|c| !matches!(c, Command::Qed(..)) || n.next() != Some(missing));
        assert_eq!(n.next(), Some(4));
        bloop::check_commands(proof.clone()).unwrap();
        assert!(!is_accepted(|_| {}, proof), "{missing}");
    }
}

#[test]
fn every_layer_starts_with_the_basic_functions() {
    assert_eq!(definitions()[..2], basics());
    // These aren't where they have to be, or another function is.
    let changes: [fn(&mut Vec<Command>); 3] =
        [|d| drop(d.remove(0)), |d| d.swap(0, 1), |d| d[1] = d[2].clone()];
    for change in changes {
        let mut definitions = definitions();
        change(&mut definitions);
        let error = ProvedLayer::new(LAYER, definitions, ascii::prove()).err().unwrap();
        assert!(error.contains("basic functions"), "{error}");
    }
}
