//! The certificate that `bloop-proofs export` writes, on its own.

use bloop::{Checker, Command, Tail, Term};
use bloop::{check_bytes, check_claims, decode, encode, unpad};
use bloop_proofs::canonical::claims;
use std::{fs, path::Path, process::Command as Process};

/// Reject a panic or signal even when the file is supposed to fail.
fn run(command: &str, path: &Path, expected: i32) {
    let mut process = Process::new(env!("CARGO_BIN_EXE_bloop-proofs"));
    let output = process.args([command, "canonical"]).arg(path).output().unwrap();
    assert_eq!(
        output.status.code(), Some(expected),
        "{command} {path:?}: {}", String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn an_exported_certificate_stands_alone() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let path = directory.join("canonical.bin");
    run("export", &path, 0);
    let certificate = fs::read(&path).unwrap();
    // It is an ordinary program, for any checker.
    check_bytes(&certificate).unwrap();
    run("check", &path, 0);

    // The text is the same program.
    let text_path = directory.join("canonical.bloop");
    run("export", &text_path, 0);
    run("check", &text_path, 0);
    let program = decode(&unpad(&certificate).unwrap()).unwrap();
    let text = fs::read_to_string(&text_path).unwrap();
    assert_eq!(bloop_ascii::parse(&text).unwrap(), program);
    exercise_parser_and_grammar(&program);

    // An ordinary valid program does not establish the requested theorems.
    fs::write(&text_path, "define e e e\n").unwrap();
    run("check", &text_path, 1);

    fs::write(&text_path, "define e e").unwrap();
    run("check", &text_path, 1);

    // A certificate for something else doesn't pass, even if its proof is right.
    let rejected = |program: Vec<Command>, why: &str| {
        let e = check_claims(&claims(), program).unwrap_err();
        assert!(e.contains(why), "{e}");
    };
    rejected(program[1..].to_vec(), "aren't the ones");
    let qeds: Vec<_> = program.iter().enumerate()
        .filter_map(|(i, cmd)| matches!(cmd, Command::Qed(..)).then_some(i))
        .collect();
    assert_eq!(qeds.len(), 6);
    for (claim, i) in qeds.into_iter().enumerate() {
        let mut changed = program.clone();
        let Command::Qed(_, _, r) = &mut changed[i] else { unreachable!() };
        *r = Term::e();
        rejected(changed, &format!("doesn't state claim {claim}"));
    }

    // Nor does one that states the theorems but doesn't prove them.
    let mut unproved = program;
    let step = unproved.iter().position(|cmd| matches!(cmd, Command::Induct(..))).unwrap();
    unproved.remove(step);
    assert!(check_claims(&claims(), unproved).is_err());

    // A damaged file is an error, not a crash.
    fs::write(&path, &certificate[..certificate.len() / 2]).unwrap();
    run("check", &path, 1);
}

/// What the parser in the proof gives for a text.
fn run_parser(checker: &mut Checker, parse: u32, text: &str) -> Vec<bool> {
    let bits = text.bytes().flat_map(|b| (0..8).map(move |i| (b >> i) & 1 == 1));
    let call = Term::call(parse, Term::literal(bits.collect()), Term::e());
    checker.normalize(&call, None).unwrap().unwrap().bits.clone()
}

/// Use just the definitions of the finished proof, with its final numbering.
fn exercise_parser_and_grammar(program: &[Command]) {
    let mut checker = Checker::default();
    let mut claims = Vec::new();
    for cmd in program {
        match cmd {
            Command::Define(_) => checker.run(cmd).unwrap(),
            Command::Qed(_, l, _) => claims.push(l),
            _ => {}
        }
    }
    let Tail::Call(parse, ..) = claims[0].tail else { panic!("missing parser") };
    let Tail::Call(accept, _, start) = &claims[3].tail else { panic!("missing grammar") };
    for text in ["", "define e e e\n", "rewrite e S\n", "define 01.v2 f0 v1 e 10\n"] {
        let program = encode(&bloop_ascii::parse(text).unwrap());
        assert_eq!(run_parser(&mut checker, parse, text), [vec![true], program].concat());
    }
    let wrong = [
        "\0", "define e e e", "define  e e e\n", "rewrite v01 B\n", "define e e\n",
        "define e e e\n\0", "define e e e \n", "Define e e e\n", "define e e e\ndefine",
    ];
    for text in wrong {
        assert_eq!(run_parser(&mut checker, parse, text), [], "{text:?}");
    }
    let mut test = |t: Term, ok: bool| {
        let result = checker.normalize(&t, None).unwrap().unwrap();
        assert_eq!(result, Term::literal(vec![true; usize::from(ok)]), "{t:?}");
    };
    let mut binary = |bits: Vec<bool>, ok| {
        test(Term::call(*accept, Term::literal(bits), (**start).clone()), ok);
    };
    binary(vec![], true);
    binary(vec![false], false);
    binary(vec![false; 8], true);
    binary(vec![false; 9], false);
    // `rewrite e`, with an empty path.
    binary("0100000".bytes().map(|b| b == b'1').collect(), false);
    // Rewriting the variable numbered 2^31, and 2^32, which has 33 bits.
    for (zeros, ok) in [(31, true), (32, false)] {
        let program = format!("01010{}11011001", "10".repeat(zeros));
        binary(program.bytes().map(|b| b == b'1').collect(), ok);
    }
    // An index with a trailing zero in a define command.
    binary("00101000000".bytes().map(|b| b == b'1').collect(), false);
}
