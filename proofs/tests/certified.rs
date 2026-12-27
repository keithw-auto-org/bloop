//! Canonical ASCII as a layer that is proved right, and what it verifies.

use bloop::{Certified, Command, Layer, VerifyError, Wrong};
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
    // Not a number, though it has the digits for one.
    let long = format!("define e e e\nqed {} e e\n", "1".repeat(5000));
    assert!(matches!(ascii.verify(long.as_bytes(), program()), Err(Wrong::Line(1))));

    // The same from the bytes of both files.
    let bytes = bloop::pack(&bloop::encode(&program()));
    assert_eq!(ascii.verify_bytes(claims.as_bytes(), &bytes).unwrap(), claimed);
    assert!(ascii.verify_bytes(claims.as_bytes(), &bytes[1..]).is_err());
    assert!(ascii.verify_bytes(claims.as_bytes(), &[]).is_err());

    // And from two texts, where an error says which of them it's about.
    let text = ASSOCIATIVE.as_bytes();
    assert_eq!(ascii.verify_text(claims.as_bytes(), text).unwrap(), claimed);
    let spaced_proof = ASSOCIATIVE.replacen("induct ", "induct  ", 1);
    assert!(matches!(
        ascii.verify_text(claims.as_bytes(), spaced_proof.as_bytes()),
        Err(VerifyError::ProgramLine(4))
    ));
    assert!(matches!(
        ascii.verify_text(spaced.as_bytes(), text),
        Err(VerifyError::SourceLine(1))
    ));

    // An error that isn't about how either is written is about neither.
    for (source, program) in [("", "qed t0 e e\n"), (claims, "define e e e\n")] {
        let result = ascii.verify_text(source.as_bytes(), program.as_bytes());
        assert!(matches!(result, Err(VerifyError::Other(_))), "{result:?}");
    }

    // A claim about a function that is only defined after it isn't understood.
    let early = "qed t0 f0 e e e\ndefine e e e\n";
    let proof = "define e e e\nrewrite f0 e e B\nqed t0 f0 e e e\n";
    let Err(Wrong::Other(why)) = ascii.verify(early.as_bytes(), parse(proof).unwrap()) else {
        panic!("a claim came before what it is about");
    };
    assert!(why.contains("without a definition"), "{why}");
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
    let made = [canonical::prove(), meaning::prove()];
    let proofs = || made.clone();
    assert!(is_accepted(|_| {}, proofs()));
    // Other functions, for which nothing like that is proved.
    assert!(!is_accepted(|layer| layer.parse = f::READ, proofs()));
    assert!(!is_accepted(|layer| layer.meaning = f::TAIL, proofs()));
    assert!(!is_accepted(|layer| layer.filter -= 1, proofs()));
    assert!(!is_accepted(|layer| layer.print = f::PARSE, proofs()));
    assert!(!is_accepted(|layer| layer.and = f::APPEND, proofs()));
    assert!(!is_accepted(|layer| layer.tail = 1_000_000, proofs()));
    // A proof that is right, and only lacks one of the statements.
    for (which, count) in [(0, 6), (1, 4)] {
        for missing in 0..count {
            let mut proofs = proofs();
            let statements = |command: &Command| matches!(command, Command::Qed(..));
            assert_eq!(proofs[which].iter().filter(|c| statements(c)).count(), count);
            let mut n = 0..;
            proofs[which].retain(|c| !statements(c) || n.next() != Some(missing));
            bloop::check_commands(proofs[which].clone()).unwrap();
            // These are true of the layer too, but it doesn't need them.
            let extra = [(0, 2), (0, 3), (0, 4), (1, 2)].contains(&(which, missing));
            assert_eq!(is_accepted(|_| {}, proofs), extra, "{which} {missing}");
        }
    }
    // Proofs that have no statements, or are in the wrong order.
    let [mut text, meaning] = proofs();
    text.retain(|command| !matches!(command, Command::Qed(..)));
    assert!(!is_accepted(|_| {}, [text, meaning]));
    let [text, meaning] = proofs();
    assert!(!is_accepted(|_| {}, [meaning, text]));
}
