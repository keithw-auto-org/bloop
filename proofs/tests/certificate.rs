//! The certificate that `bloop-proofs export` writes, on its own.

use bloop::{Command, Term, check_bytes, decode, encode, pack, unpad};
use bloop_proofs::injective::check;
use std::{fs, path::Path, process::Command as Process};

/// Runs the `bloop-proofs` command, and says whether it succeeded.
fn run(command: &str, path: &Path) -> bool {
    let mut process = Process::new(env!("CARGO_BIN_EXE_bloop-proofs"));
    process.arg(command).arg(path).output().unwrap().status.success()
}

#[test]
fn an_exported_certificate_stands_alone() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let path = directory.join("injective.bin");
    assert!(run("export", &path));
    let certificate = fs::read(&path).unwrap();
    // It is an ordinary program, for any checker.
    check_bytes(&certificate).unwrap();
    assert!(run("check", &path));

    // The text is the same program.
    let text_path = directory.join("injective.bloop");
    assert!(run("export", &text_path));
    assert!(run("check", &text_path));
    let program = decode(&unpad(&certificate).unwrap()).unwrap();
    let text = fs::read_to_string(&text_path).unwrap();
    assert_eq!(bloop_ascii::parse(&text).unwrap(), program);
    // An ordinary valid program does not establish the requested theorems.
    fs::write(&text_path, "define e e e\n").unwrap();
    assert!(!run("check", &text_path));

    // A certificate for something else doesn't pass, even if its proof is right.
    let rejected = |program: Vec<Command>, why: &str| {
        let e = check(&pack(&encode(&program))).unwrap_err();
        assert!(e.contains(why), "{e}");
    };
    rejected(program[1..].to_vec(), "this printer");
    rejected(program[..program.len() - 1].to_vec(), "1 theorems");
    let mut swapped = program.clone();
    let last = swapped.len() - 1;
    let first = swapped.iter().position(|cmd| matches!(cmd, Command::Qed(..))).unwrap();
    swapped.swap(first, last);
    rejected(swapped, "first theorem");
    let mut stronger = program.clone();
    let Some(Command::Qed(_, l, _)) = stronger.last_mut() else { panic!("no qed") };
    *l = Term::e();
    rejected(stronger, "second theorem");
    // Nor does one that states the theorems but doesn't prove them.
    let mut unproved = program;
    let step = unproved.iter().position(|cmd| matches!(cmd, Command::Induct(..))).unwrap();
    unproved.remove(step);
    assert!(check(&pack(&encode(&unproved))).is_err());

    // A damaged file is an error, not a crash.
    fs::write(&path, &certificate[..certificate.len() / 2]).unwrap();
    assert!(!run("check", &path));
}
