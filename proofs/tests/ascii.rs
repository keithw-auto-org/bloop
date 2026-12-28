//! The proof about canonical ASCII that `bloop-proofs export` writes, on its own.

use bloop::{Command, Term};
use bloop::{check_bytes, check_claims, decode, unpad};
use bloop_proofs::ascii::claims;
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
fn an_exported_proof_stands_alone() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let path = directory.join("ascii.bin");
    run("export", &path, 0);
    let proof = fs::read(&path).unwrap();
    // It is an ordinary program, for any checker.
    check_bytes(&proof).unwrap();
    run("check", &path, 0);

    // The text is the same program.
    let text_path = directory.join("ascii.bloop");
    run("export", &text_path, 0);
    run("check", &text_path, 0);
    let program = decode(&unpad(&proof).unwrap()).unwrap();
    let text = fs::read_to_string(&text_path).unwrap();
    assert_eq!(bloop_ascii::parse(&text).unwrap(), program);

    // An ordinary valid program does not prove the two equations.
    fs::write(&text_path, "define e e e\n").unwrap();
    run("check", &text_path, 1);

    fs::write(&text_path, "define e e").unwrap();
    run("check", &text_path, 1);

    // A proof of something else doesn't pass, even if it's right.
    let rejected = |program: Vec<Command>, why: &str| {
        let e = check_claims(&claims(), program).unwrap_err();
        assert!(e.contains(why), "{e}");
    };
    rejected(program[1..].to_vec(), "aren't the ones");
    let qeds: Vec<_> = program.iter().enumerate()
        .filter_map(|(i, cmd)| matches!(cmd, Command::Qed(..)).then_some(i))
        .collect();
    assert_eq!(qeds.len(), 2);
    for (claim, i) in qeds.into_iter().enumerate() {
        let mut changed = program.clone();
        let Command::Qed(_, _, r) = &mut changed[i] else { unreachable!() };
        *r = Term::e();
        rejected(changed, &format!("doesn't state claim {claim}"));
    }

    // Nor does one that states them but doesn't prove them.
    let mut unproved = program;
    let step = unproved.iter().position(|cmd| matches!(cmd, Command::Induct(..))).unwrap();
    unproved.remove(step);
    assert!(check_claims(&claims(), unproved).is_err());

    // A damaged file is an error, not a crash.
    fs::write(&path, &proof[..proof.len() / 2]).unwrap();
    run("check", &path, 1);
}
