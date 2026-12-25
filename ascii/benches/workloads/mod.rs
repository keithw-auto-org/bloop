//! The programs the benchmarks check or print, each as its encoded bits, so
//! that only that is measured, from decoding on.

use bloop_ascii::{PRINTER, certificate, parse};
use std::fmt::Write;

pub struct Workload {
    pub name: &'static str,
    pub program: Vec<bool>,
}

const REVERSE_TWICE: &str = include_str!("../../tests/examples/reverse_twice.txt");

/// Programs to check.
pub fn checks() -> Vec<Workload> {
    [
        // A small hand-written proof: the cost of getting started.
        ("small_proof", encode(REVERSE_TWICE)),
        // One large normalization: the printer run on a program's bits.
        ("certify_small_proof", certify(REVERSE_TWICE)),
        ("certify_printer", certify(PRINTER)),
        // Many small normalizations over a library, with and without repeats.
        ("distinct_rewrites", rewrites(2000, 2000)),
        ("repeated_rewrites", rewrites(2000, 100)),
        // Generated proofs that unfold one call per command: at the top of the
        // term, and deep inside it, as when stepping a machine's large state.
        ("long_chain", chain(1000, 0)),
        ("deep_chain", chain(1000, 500)),
        ("shared_recursion", shared_recursion(16)),
        ("unused_argument", unused_argument(8192)),
    ]
    .map(|(name, program)| Workload { name, program })
    .into()
}

/// Programs to print in canonical ASCII. The second is about four times the
/// size of the first, to show how the cost of printing grows.
pub fn prints() -> Vec<Workload> {
    [("print_500_rewrites", rewrites(500, 500)), ("print_2000_rewrites", rewrites(2000, 2000))]
        .map(|(name, program)| Workload { name, program })
        .into()
}

/// As large as the second print workload, with one trailing bit.
pub fn damaged() -> Workload {
    let mut program = rewrites(2000, 2000);
    program.push(false);
    Workload { name: "print_damaged_tail", program }
}

/// The two occurrences of v1 in f1 must share the call to f2.
fn shared_recursion(bytes: usize) -> Vec<bool> {
    let word = "00000001".repeat(bytes);
    encode(&format!("\
define v1 v1 v1
define f0 v1 v1 e e
define e f2 v0 f0 v0 e f1 e f2 v0 f0 v0 e
rewrite f2 00000001 e B
rewrite f2 00000001 1 B
rewrite f2 {word} e B
qed t2 f2 {word} e e
"))
}

/// Warm the cache with the one step. The zero step can ignore the traversal.
fn unused_argument(bits: usize) -> Vec<bool> {
    let word = "0".repeat(bits);
    encode(&format!("\
define 1 e e
define e e f1 v0 f0 v1 e
define e f2 v0 e f2 v0 e
rewrite f1 1 e B
rewrite f1 1 1 B
rewrite f1 0 f2 {word} e B
qed t2 f1 0 f2 {word} e e
"))
}

fn encode(text: &str) -> Vec<bool> {
    bloop::encode(&parse(text).unwrap())
}

/// The certificate that `text` is what the Bloop printer prints for its program.
fn certify(text: &str) -> Vec<bool> {
    certificate(&encode(text), text.as_bytes()).unwrap()
}

/// `n` proofs that a numeral prints in decimal as it should, for numbers below `distinct`.
fn rewrites(n: u32, distinct: u32) -> Vec<bool> {
    let mut src = PRINTER.to_string();
    for i in 0..n {
        let (numeral, printed) = (numeral(i % distinct), ascii(&(i % distinct).to_string()));
        writeln!(src, "rewrite f16 {numeral} e B").unwrap();
        writeln!(src, "qed t{i} f16 {numeral} e {printed}").unwrap();
    }
    encode(&src)
}

/// A proof that appending `n` bits to `v0` puts them in front of it, inside
/// `depth` calls that can't unfold. Each command unfolds one call in the
/// theorem before.
fn chain(n: usize, depth: usize) -> Vec<bool> {
    let bits: String = (0..n).map(|i| if i % 3 == 0 { '1' } else { '0' }).collect();
    let mut src = "define v1 0.f0 v0 v1 1.f0 v0 v1\n".to_string();
    let (around, down) = ("f0 v1 ".repeat(depth), "B".repeat(depth));
    let mut fact = format!("{around}f0 {bits} v0");
    for (i, case) in bits.chars().chain(['e']).enumerate() {
        writeln!(src, "rewrite {fact} B{down}{} f0@{case}", "S".repeat(i)).unwrap();
        fact = format!("t{i}");
    }
    writeln!(src, "qed {fact} {around}f0 {bits} v0 {around}{bits}.v0").unwrap();
    encode(&src)
}

/// The numeral for `n`: binary, least significant bit first, no trailing zeros.
fn numeral(n: u32) -> String {
    match n {
        0 => "e".into(),
        _ => format!("{n:b}").chars().rev().collect(),
    }
}

/// ASCII text as a literal: each byte's bits, least significant first.
fn ascii(text: &str) -> String {
    text.bytes().flat_map(|b| format!("{b:08b}").chars().rev().collect::<Vec<_>>()).collect()
}
