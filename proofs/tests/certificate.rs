//! The certificate that `bloop-proofs export` writes, on its own.

use bloop::{Checker, Command, Eqn, Fact, Step, Tail, Term};
use bloop::{check_bytes, decode, encode, pack, unpad};
use bloop_proofs::canonical::check;
use std::{fs, path::Path, process::Command as Process};

/// Reject a panic or signal even when the file is supposed to fail.
fn run(command: &str, path: &Path, expected: i32) {
    let mut process = Process::new(env!("CARGO_BIN_EXE_bloop-proofs"));
    let output = process.arg(command).arg(path).output().unwrap();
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
    exercise_recognizers(&program);

    // An ordinary valid program does not establish the requested theorems.
    fs::write(&text_path, "define e e e\n").unwrap();
    run("check", &text_path, 1);

    fs::write(&text_path, "define e e").unwrap();
    run("check", &text_path, 1);

    // A certificate for something else doesn't pass, even if its proof is right.
    let rejected = |program: Vec<Command>, why: &str| {
        let e = check(&pack(&encode(&program))).unwrap_err();
        assert!(e.contains(why), "{e}");
    };
    rejected(program[1..].to_vec(), "this printer");
    rejected(program[..program.len() - 1].to_vec(), "5 theorems");
    let qeds: Vec<_> = program.iter().enumerate()
        .filter_map(|(i, cmd)| matches!(cmd, Command::Qed(..)).then_some(i))
        .collect();
    assert_eq!(qeds.len(), 6);
    let mut swapped = program.clone();
    swapped.swap(qeds[0], qeds[1]);
    rejected(swapped, "first theorem");
    let reasons =
        ["first theorem", "second theorem", "completeness", "soundness", "domain", "joining"];
    for (i, why) in reasons.into_iter().enumerate() {
        let mut changed = program.clone();
        let Command::Qed(_, _, r) = &mut changed[qeds[i]] else { unreachable!() };
        *r = Term::e();
        rejected(changed, why);
    }
    let mut changed = program.clone();
    let Command::Qed(_, term, _) = &program[qeds[2]] else { unreachable!() };
    let Tail::Call(c, ..) = term.tail else { unreachable!() };
    let mut defs = changed.iter_mut().filter(|cmd| matches!(cmd, Command::Define(_)));
    *defs.nth(c as usize).unwrap() = Command::Define([Term::e(), Term::e(), Term::e()]);
    rejected(changed, "wrong canonical text recognizer");

    // Nor does one that states the theorems but doesn't prove them.
    let mut unproved = program;
    let step = unproved.iter().position(|cmd| matches!(cmd, Command::Induct(..))).unwrap();
    unproved.remove(step);
    assert!(check(&pack(&encode(&unproved))).is_err());

    // A damaged file is an error, not a crash.
    fs::write(&path, &certificate[..certificate.len() / 2]).unwrap();
    run("check", &path, 1);
}

/// Use just the definitions of the finished proof, with its final numbering.
fn exercise_recognizers(program: &[Command]) {
    let mut checker = Checker::default();
    let mut claims = Vec::new();
    for cmd in program {
        match cmd {
            Command::Define(_) => checker.run(cmd).unwrap(),
            Command::Qed(_, l, _) => claims.push(l),
            _ => {}
        }
    }
    let Tail::Call(c, ..) = claims[2].tail else { panic!("missing recognizer") };
    let Tail::Call(accept, _, start) = &claims[4].tail else { panic!("missing grammar") };
    let mut next = 0;
    let mut test = |t: Term, ok: bool| {
        checker.run(&Command::Rewrite(Fact::Term(t), vec![Step::B], None)).unwrap();
        let (input, result) = checker.statement(Eqn::Thm(next)).unwrap();
        assert_eq!(result, Term::literal(vec![true; usize::from(ok)]), "{input:?}");
        next += 1;
    };
    for (text, ok) in [
        ("", true), ("\0", false), ("define e e e\n", true),
        ("define e e e", false), ("define  e e e\n", false),
        ("rewrite v01 B\n", false), ("rewrite e S\n", true),
    ] {
        let bits = text.bytes().flat_map(|b| (0..8).map(move |i| (b >> i) & 1 == 1));
        test(Term::call(c, Term::literal(bits.collect()), Term::e()), ok);
    }
    let mut binary = |bits: Vec<bool>, ok| {
        test(Term::call(*accept, Term::literal(bits), (**start).clone()), ok);
    };
    binary(vec![], true);
    binary(vec![false], false);
    binary(vec![false; 8], true);
    binary(vec![false; 9], false);
    // `rewrite e`, with an empty path.
    binary("0100000".bytes().map(|b| b == b'1').collect(), false);
    // The numeral for 2^32 still has a perfectly good binary spelling.
    let wide = format!("01010{}11011001", "10".repeat(32));
    binary(wide.bytes().map(|b| b == b'1').collect(), true);
    // An index with a trailing zero in a define command.
    binary("00101000000".bytes().map(|b| b == b'1').collect(), false);
}
