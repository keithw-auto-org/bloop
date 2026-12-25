//! `lib/decimal.bloop`: printing numerals in decimal, checked by normalizing
//! `f16` on numerals and confirming the text with `qed`. Everything here,
//! the library included, is canonical ASCII, read with the Rust parser.

use bloop_ascii::{parse, spell};

const DECIMAL: &str = include_str!("../lib/decimal.bloop");

/// Checks a program given in canonical ASCII.
fn check(src: &str) -> bloop::Result<()> {
    bloop::check_bits(&bloop::encode(&parse(src)?))
}

/// The numeral for `n`: binary, least significant bit first, no trailing zeros.
fn numeral(mut n: u64) -> String {
    let mut bits = String::new();
    while n > 0 {
        bits.push(if n & 1 == 1 { '1' } else { '0' });
        n >>= 1;
    }
    if bits.is_empty() { "e".into() } else { bits }
}

/// ASCII text as a Bloop literal: each byte's bits, least significant first.
fn text(s: &str) -> String {
    let bits: String = s
        .bytes()
        .flat_map(|byte| (0..8).map(move |i| if byte >> i & 1 == 1 { '1' } else { '0' }))
        .collect();
    if bits.is_empty() { "e".into() } else { bits }
}

/// A program claiming that `f16` prints the numeral `n` as `s`.
fn prints(n: &str, s: &str) -> String {
    format!("{DECIMAL}rewrite f16 {n} e B\nqed t0 f16 {n} e {}\n", text(s))
}

#[test]
fn library_is_canonical_and_accepted() {
    assert_eq!(spell(&bloop::encode(&parse(DECIMAL).unwrap())).unwrap(), DECIMAL);
    check(DECIMAL).unwrap();
}

#[test]
fn small_numbers() {
    for n in 0..=300 {
        check(&prints(&numeral(n), &n.to_string())).unwrap();
    }
}

#[test]
fn many_numbers_in_one_program() {
    // Each number twice, far apart, so that remembered results are used
    // again after the checker has collected the terms in between.
    let mut src = DECIMAL.to_string();
    for i in 0..600 {
        let (n, s) = (numeral(i % 300), text(&(i % 300).to_string()));
        src += &format!("rewrite f16 {n} e B\nqed t{i} f16 {n} e {s}\n");
    }
    bloop::check_bits(&bloop::encode(&parse(&src).unwrap())).unwrap();
}

#[test]
fn large_numbers() {
    for n in [999, 1000, 1009, 4096, 65535, 99999, 123_456_789, (1 << 31) - 1, u32::MAX as u64] {
        check(&prints(&numeral(n), &n.to_string())).unwrap();
    }
}

#[test]
fn trailing_zeros_print_the_same() {
    // 0110 is 6; 01100 is 6 with a trailing zero, which `f16` tolerates.
    check(&prints("01100", "6")).unwrap();
}

#[test]
fn the_example_in_decimal_md() {
    check(&format!("{DECIMAL}rewrite f16 1011 e B\nqed t0 f16 1011 e 1000110011001100\n")).unwrap();
}

#[test]
fn wrong_text_is_rejected() {
    assert!(check(&prints(&numeral(205), "250")).is_err());
    assert!(check(&prints("e", "")).is_err());
    assert!(check(&prints(&numeral(10), "010")).is_err());
}
