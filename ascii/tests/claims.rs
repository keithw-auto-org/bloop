//! What a program claims, and whether another one proves it.

mod common;

use bloop::{Command, Eqn, decode, encode};
use bloop_ascii::{claims, parse, spell, verify};
use common::Rng;

const ASSOCIATIVE: &str = include_str!("examples/append_associative.txt");
const REVERSE_TWICE: &str = include_str!("examples/reverse_twice.txt");

/// The definitions and statements of a program, by another way.
fn without_proof(program: &[Command]) -> Vec<Command> {
    let keep = |cmd: &Command| match cmd {
        Command::Define(_) => Some(cmd.clone()),
        Command::Qed(_, l, r) => Some(Command::Qed(Eqn::Thm(0), l.clone(), r.clone())),
        Command::Rewrite(..) | Command::Induct(..) => None,
    };
    program.iter().filter_map(keep).collect()
}

#[test]
fn claims_leave_out_the_proof() {
    let claimed = |text: &str| spell(&encode(&claims(&parse(text).unwrap()).unwrap())).unwrap();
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
fn claims_of_random_programs() {
    let mut rng = Rng(0xc1a1_3355);
    let (mut kept, mut dropped) = (0, 0);
    for _ in 0..300 {
        let program = decode(&encode(&rng.program(6))).unwrap();
        let claims = claims(&program).unwrap();
        assert_eq!(claims, without_proof(&program));
        kept += claims.len();
        dropped += program.len() - claims.len();
    }
    assert!(kept > 100 && dropped > 100, "{kept} kept, {dropped} dropped");
}

#[test]
fn a_program_is_checked_against_claims_in_ascii() {
    let program = parse(ASSOCIATIVE).unwrap();
    let source = spell(&encode(&claims(&program).unwrap())).unwrap();
    // A source may have only the claims, or its own proof as well.
    assert_eq!(verify(&source, program.clone()), Ok(1));
    assert_eq!(verify(ASSOCIATIVE, program.clone()), Ok(1));
    // The claims themselves don't prove anything.
    assert!(verify(&source, claims(&program).unwrap()).is_err());
    assert!(verify(REVERSE_TWICE, program.clone()).is_err());
    let stronger = source.replace("f0 v0 f0 v1 v2\n", "f0 v1 f0 v0 v2\n");
    assert_ne!(stronger, source);
    let error = verify(&stronger, program).unwrap_err();
    assert!(error.contains("doesn't state claim 0"), "{error}");
}
