//! The Bloop printer, which defines canonical ASCII.
//! The text it prints for a program has to parse as that program, and malformed
//! programs must print with an error byte, which never appears in canonical ASCII.

mod common;

use bloop::{Command, check_bits, decode, encode};
use bloop_ascii::{PRINTER, functions::ASCII_PRINT, check_printed, parse, spell};
use common::Rng;

/// Checks that the Bloop printer prints these bits as exactly `text`.
fn prints_bits(bits: &str, text: &[u8]) {
    let bits: Vec<bool> = bits
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| b == b'1')
        .collect();
    if let Err(e) = check_printed(&bits, text) {
        panic!("expected {text:?}: {e}");
    }
}

#[test]
fn printer_is_canonical_and_accepted() {
    let commands = parse(PRINTER).unwrap();
    assert!(commands.iter().all(|cmd| matches!(cmd, Command::Define(_))));
    assert_eq!(commands.len(), ASCII_PRINT as usize + 1);
    assert_eq!(spell(&encode(&commands)).unwrap(), PRINTER);
    assert_eq!(commands, bloop_ascii::printer_definitions());
    assert_eq!(bloop::pack(&encode(&commands)).as_slice(), bloop_ascii::PACKED_PRINTER);
    check_bits(&encode(&commands)).unwrap();
}

#[test]
fn doc_examples() {
    let basic = include_str!("examples/basic_definitions.txt");
    let not_not = format!("{basic}{}", include_str!("examples/not_not_proof.txt"));
    for text in [
        include_str!("examples/append_associative.txt"),
        include_str!("examples/reverse_twice.txt"),
        include_str!("examples/addition.txt"),
        &not_not,
    ] {
        let program = encode(&parse(text).unwrap());
        check_printed(&program, text.as_bytes()).unwrap();
    }
}

#[test]
fn malformed_programs_print_an_error_byte() {
    // Either one-bit prefix of a command gives the same error output.
    prints_bits("0", b"\0");
    prints_bits("1", b"\0");
    // A program cut off partway through a command.
    prints_bits("00", b"define\0");
    // `rewrite e`, with an empty path.
    prints_bits("01 0 00 00 1", b"rewrite e\0");
    // An index with a trailing 0: `define v1 e e`, with v1's index written 1 0 0.
    // Its digits are printed before the error shows.
    prints_bits("00 10 100 00 00", b"define v0\0");
    // A complete command followed by a stray bit.
    prints_bits("00 00 00 00 0", b"define e e e\n\0");
}

#[test]
fn a_wrong_text_is_not_proved() {
    let program = encode(&parse("define e e e\n").unwrap());
    assert!(check_printed(&program, b"define e e e\n").is_ok());
    assert!(check_printed(&program, b"define e e 0\n").is_err());
}

#[test]
fn the_printer_prints_itself() {
    let program = parse(PRINTER).unwrap();
    check_printed(&encode(&program), PRINTER.as_bytes()).unwrap();
}

#[test]
fn printing_by_command_is_printing_at_once() {
    // The proof says so for the printer. This is about the code that uses it.
    let mut rng = Rng(0x101_47);
    for _ in 0..50 {
        let program = encode(&rng.program(4));
        check_printed(&program, spell(&program).unwrap().as_bytes()).unwrap();
        // Cut off anywhere, the printer rejects it, unless it's still a program.
        for len in (0..program.len()).step_by(7) {
            let part = &program[..len];
            match spell(part) {
                Ok(text) => check_printed(part, text.as_bytes()).unwrap(),
                Err(_) => assert!(decode(part).is_err()),
            }
        }
    }
}

#[test]
fn exact_output_can_contain_nul_but_canonical_text_cannot() {
    check_printed(&[false], b"\0").unwrap();
    assert!(parse("\0").is_err());
}

#[test]
fn an_index_has_at_most_32_bits() {
    // `define vN e e`, for the largest N and the next number. The printer
    // prints that one's digits before the error shows.
    let with = |numeral: &str| {
        let index: String = numeral.chars().flat_map(|b| ['1', b]).chain(['0']).collect();
        format!("00 10 {index} 00 00")
    };
    prints_bits(&with(&"1".repeat(32)), b"define v4294967295 e e\n");
    prints_bits(&with(&format!("{}1", "0".repeat(32))), b"define v4294967296\0");
    prints_bits(&with(&"1".repeat(40)), b"define v1099511627775\0");
}
