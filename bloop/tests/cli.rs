//! The binary's exit status on a stored program.

use std::io::Write;
use std::process::{Command, Stdio};

/// Packs bits into bytes as stored: the bits, a `1`, then zeros to the byte boundary,
/// with each byte filled from its least significant bit.
fn store(bits: &str) -> Vec<u8> {
    let mut bits: Vec<u8> = bits
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| b - b'0')
        .collect();
    bits.push(1);
    bits.resize(bits.len().next_multiple_of(8), 0);
    bits.chunks(8)
        .map(|byte| byte.iter().rev().fold(0, |acc, b| acc << 1 | b))
        .collect()
}

fn exit_code(input: &[u8]) -> i32 {
    let mut child = Command::new(env!("CARGO_BIN_EXE_bloop"))
        .stdin(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait().unwrap().code().unwrap()
}

/// `define v1 0.f0 v0 v1 1.f0 v0 v1`, as spelled out in the doc.
const APPEND: &str = "00  10 110  01 0 11 0 10 0 10 110  01 1 11 0 10 0 10 110";

#[test]
fn accepts_with_status_0() {
    assert_eq!(exit_code(&store(APPEND)), 0);
    assert_eq!(exit_code(&store("")), 0);
}

#[test]
fn rejects_with_status_1() {
    assert_eq!(exit_code(&store(&APPEND[..APPEND.len() - 1])), 1); // truncated
    assert_eq!(exit_code(&store("00 00 00 11 0 00 00")), 1); // base calls f0 itself
    assert_eq!(exit_code(b""), 1); // no end marker
}
