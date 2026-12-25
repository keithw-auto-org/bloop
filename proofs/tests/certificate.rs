//! The certificate that `bloop-proofs export` writes, on its own.

use bloop::{Command, Term, check_bytes, decode, encode, pack, unpad};
use bloop_proofs::injective::check;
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
    let path = directory.join("injective.bin");
    run("export", &path, 0);
    let certificate = fs::read(&path).unwrap();
    // It is an ordinary program, for any checker.
    check_bytes(&certificate).unwrap();
    run("check", &path, 0);

    // The text is the same program.
    let text_path = directory.join("injective.bloop");
    run("export", &text_path, 0);
    run("check", &text_path, 0);
    let program = decode(&unpad(&certificate).unwrap()).unwrap();
    let text = fs::read_to_string(&text_path).unwrap();
    assert_eq!(bloop_ascii::parse(&text).unwrap(), program);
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
    rejected(program[..program.len() - 1].to_vec(), "3 theorems");
    let mut swapped = program.clone();
    let first = swapped.iter().position(|cmd| matches!(cmd, Command::Qed(..))).unwrap();
    let second = swapped.iter().enumerate().skip(first + 1)
        .find(|(_, cmd)| matches!(cmd, Command::Qed(..))).unwrap().0;
    swapped.swap(first, second);
    rejected(swapped, "first theorem");
    let mut stronger = program.clone();
    let Some(Command::Qed(_, l, _)) = stronger.get_mut(second) else { panic!("no qed") };
    *l = Term::e();
    rejected(stronger, "second theorem");
    // Nor does one that states the theorems but doesn't prove them.
    let mut unproved = program;
    let step = unproved.iter().position(|cmd| matches!(cmd, Command::Induct(..))).unwrap();
    unproved.remove(step);
    assert!(check(&pack(&encode(&unproved))).is_err());

    // A damaged file is an error, not a crash.
    fs::write(&path, &certificate[..certificate.len() / 2]).unwrap();
    run("check", &path, 1);
}
