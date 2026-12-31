//! Named text as a layer that is proved right, and what it verifies.

use bloop::{ProvedLayer, SAME, Wrong};
use bloop_named_text::{LAYER, definitions, parse};
use bloop_proofs::{named_text, proved_named_text_by};

const ASSOCIATIVE: &str = include_str!("../../named-text/tests/examples/append_associative.txt");

#[test]
fn named_text_is_a_layer() {
    let proof = named_text::prove();
    // It says what it has to, and nothing else.
    bloop::check_claims(&named_text::claims(), proof.clone()).unwrap();
    // Other functions, for which nothing like that is proved.
    let mut other = LAYER;
    other.parse = SAME;
    assert!(ProvedLayer::new(other, definitions(), proof.clone()).is_err());

    let mut named_text = proved_named_text_by(proof).unwrap();
    // A text with its own proof, and one that only has claims.
    let program = || parse(ASSOCIATIVE.as_bytes()).unwrap();
    assert_eq!(named_text.check(ASSOCIATIVE.as_bytes()), Ok(()));
    let claims = "
        # Appending is associative.
        define f.join v1 0.(f.join v0 v1) 1.(f.join v0 v1)
        qed t.anything (f.join (f.join v0 v1) v2) (f.join v0 (f.join v1 v2))
    ";
    let wrong_name = claims.as_bytes();
    // A theorem that isn't given has no number, so this isn't the text of any program.
    assert_eq!(named_text.verify(wrong_name, program()), Err(Wrong::Text));
    let claims = claims.replace("t.anything", "f.join@e").replace("(f.join (f.join v0 v1) v2)", "(f.join e v1)")
        .replace("(f.join v0 (f.join v1 v2))", "v1");
    let trivial = "define f.x v1 0.(f.x v0 v1) 1.(f.x v0 v1) qed f.x@e (f.x e v1) v1";
    let proof = || parse(trivial.as_bytes()).unwrap();
    assert_eq!(named_text.verify(claims.as_bytes(), proof()).unwrap(), proof());
    // Something else, which happens to be false.
    let wrong = claims.replace("(f.join e v1) v1", "(f.join e v1) v0");
    assert!(matches!(named_text.verify(wrong.as_bytes(), proof()), Err(Wrong::Other(_))));
    // Not named text.
    for text in ["define f.a e e", "define f.a (e) e e", "define a e e e", "\0"] {
        assert_eq!(named_text.check(text.as_bytes()), Err(Wrong::Text));
    }
}
