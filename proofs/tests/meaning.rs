//! The proof about what a program claims, and the rule that it uses.

use bloop::{Checker, Command, Tail, Term, check_claims, decode, encode};
use bloop_ascii::{claims, parse, spell};
use bloop_proofs::meaning;

const EXAMPLES: [&str; 3] = [
    include_str!("../../ascii/tests/examples/reverse_twice.txt"),
    include_str!("../../ascii/tests/examples/append_associative.txt"),
    "define e 01 1.v205\nrewrite f12 0 e BS f3@1\nqed f3@0 e 10\nrewrite t7 BA t10\n\
     induct f1 v1 f0 1.f9 e v1 e t0 f2@e 0\nqed t12 01.f7 v0 e v1\ndefine v1 e e\n",
];

#[test]
fn the_proof_shows_what_a_program_claims() {
    let proof = meaning::prove();
    check_claims(&meaning::claims(), proof.clone()).unwrap();
    // It has to prove every statement.
    let last = proof.len() - 1;
    let without = proof[..last].to_vec();
    assert!(check_claims(&meaning::claims(), without).unwrap_err().contains("claim 3"));
}

/// The rule as it's described in `filter.rs`, a line at a time in Rust.
fn by_rule(text: &str) -> String {
    let line = |line: &str| match line.as_bytes()[0] {
        b'd' => line.to_string(),
        b'q' => format!("qed t0 {}", line.splitn(3, ' ').nth(2).unwrap()),
        _ => String::new(),
    };
    text.split_inclusive('\n').map(line).collect()
}

#[test]
fn the_rule_is_what_it_is_described_as() {
    // The Bloop function in the theorem, on its own.
    let mut checker = Checker::default();
    let mut rule = None;
    for cmd in meaning::claims() {
        match &cmd {
            Command::Define(_) => checker.run(&cmd).unwrap(),
            // The first statement ends in `and n (rule (print x))`.
            Command::Qed(_, _, Term { tail: Tail::Call(_, _, t), .. }) if rule.is_none() => {
                let Tail::Call(f, ..) = t.tail else { panic!("not a call") };
                rule = Some(f);
            }
            _ => {}
        }
    }
    for text in EXAMPLES {
        let bits = text.bytes().flat_map(|b| (0..8).map(move |i| b >> i & 1 == 1));
        let call = Term::call(rule.unwrap(), Term::literal(bits.collect()), Term::e());
        let value = checker.normalize(&call, None).unwrap().unwrap();
        let byte = |b: &[bool]| b.iter().rev().fold(0u8, |n, &b| n << 1 | u8::from(b));
        let value: Vec<u8> = value.bits.chunks(8).map(byte).collect();
        assert_eq!(String::from_utf8(value).unwrap(), by_rule(text));
        // And what the tools say.
        let claims = claims(&decode(&encode(&parse(text).unwrap())).unwrap()).unwrap();
        assert_eq!(spell(&encode(&claims)).unwrap(), by_rule(text));
    }
}
