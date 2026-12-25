//! The `bloop-ascii` command.

use bloop_ascii::{PACKED_PRINTER, PRINTER};
use std::io::Write;
use std::process::{Command, Stdio};
use std::{fs, path::Path};

/// Runs the command with some input, and gives its output or its error.
fn run(args: &[&str], input: &[u8]) -> Result<Vec<u8>, String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_bloop-ascii"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // The command may fail before it reads its input.
    let _ = child.stdin.take().unwrap().write_all(input);
    let output = child.wait_with_output().unwrap();
    match output.status.code() {
        Some(0) => Ok(output.stdout),
        Some(1) if output.stdout.is_empty() => Err(String::from_utf8(output.stderr).unwrap()),
        code => panic!("exit status {code:?}"),
    }
}

#[test]
fn converts_both_ways() {
    let example = include_str!("examples/reverse_twice.txt");
    for text in ["", "define e e e\n", example, PRINTER] {
        let binary = run(&["to-binary"], text.as_bytes()).unwrap();
        assert_eq!(run(&["to-ascii"], &binary).unwrap(), text.as_bytes());
    }
    assert_eq!(run(&["to-binary"], PRINTER.as_bytes()).unwrap(), PACKED_PRINTER);
}

#[test]
fn reads_and_writes_files() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let [text, binary, back] = ["cli.bloop", "cli.bin", "cli-back.bloop"]
        .map(|name| directory.join(name).to_str().unwrap().to_string());
    fs::write(&text, PRINTER).unwrap();
    assert_eq!(run(&["to-binary", &text, &binary], b"").unwrap(), b"");
    assert_eq!(fs::read(&binary).unwrap(), PACKED_PRINTER);
    assert_eq!(run(&["to-ascii", &binary, &back], b"").unwrap(), b"");
    assert_eq!(fs::read_to_string(&back).unwrap(), PRINTER);
    // With only an input file, the output is standard output.
    assert_eq!(run(&["to-ascii", &binary], b"").unwrap(), PRINTER.as_bytes());

    // A failure leaves an existing output alone.
    assert!(run(&["to-ascii", &text, &back], b"").is_err());
    assert_eq!(fs::read_to_string(&back).unwrap(), PRINTER);
    let error = run(&["to-ascii", "no/such/file"], b"").unwrap_err();
    assert!(error.contains("no/such/file"), "{error}");
}

#[test]
fn says_what_is_wrong() {
    let error = |command, input: &[u8]| run(&[command], input).unwrap_err();
    assert!(error("to-binary", b"define e e e\ndefine e  e e\n").contains("line 2"));
    assert!(error("to-binary", b"define e e e").contains("line feed"));
    assert!(error("to-binary", b"\xff\n").contains("ASCII"));
    assert!(error("to-ascii", b"").contains("end-of-program marker"));
    // `define e`, cut off: the bits 00 00, then the end marker.
    assert!(error("to-ascii", &[0b0001_0000]).contains("not a well-formed program"));
    assert!(run(&[], b"").unwrap_err().contains("usage"));
    assert!(run(&["to-morse"], b"").unwrap_err().contains("usage"));
}

#[test]
fn numbers_have_no_limit() {
    // `define v4294967296 e e`, whose index is too large for the checker. The
    // Bloop printer has no such limit.
    let bits = format!("0010{}1100000", "10".repeat(32));
    let program: Vec<bool> = bits.bytes().map(|b| b == b'1').collect();
    let binary = bloop::pack(&program);
    assert_eq!(run(&["to-ascii"], &binary).unwrap(), b"define v4294967296 e e\n");
}
