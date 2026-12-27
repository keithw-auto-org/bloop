//! Parsing canonical ASCII, and printing it back. That the Bloop functions for
//! these undo each other is proved. This is about the code that runs them, and
//! about whether canonical ASCII looks the way it was meant to.

mod common;

use bloop::{Case, Command, Eqn, Fact, Step, Term, check_bits, decode, encode};
use bloop_ascii::{parse, spell};
use common::Rng;

/// What the Bloop printer prints for a program.
fn print(commands: &[Command]) -> String {
    spell(&encode(commands)).unwrap()
}

/// Examples from the design doc, in canonical ASCII.
const EXAMPLES: [&str; 4] = [
    include_str!("examples/append_associative.txt"),
    include_str!("examples/reverse_twice.txt"),
    include_str!("examples/addition.txt"),
    include_str!("examples/basic_definitions.txt"),
];

#[test]
fn doc_examples_parse_check_and_print_back() {
    for text in EXAMPLES {
        let commands = parse(text).unwrap();
        check_bits(&encode(&commands)).unwrap();
        assert_eq!(print(&commands), text);
    }
}

#[test]
fn empty_program() {
    assert_eq!(print(&[]), "");
    assert_eq!(parse("").unwrap(), vec![]);
}

/// Every kind of atom, with what it means. The printer and the parser check
/// each other, but only this would notice a mistake that they share.
#[test]
fn every_kind_of_atom() {
    let (e, v, f) = (Term::e, Term::var, Term::call);
    let bits = |s: &str, t: Term| t.after(s.bytes().map(|b| b == b'1'));
    let define = |a, b, c| Command::Define([a, b, c]);
    let rewrite = |t, path: &[Step], eqn| Command::Rewrite(Fact::Term(t), path.to_vec(), eqn);
    use {Eqn::*, Step::*};
    for (text, command) in [
        // Terms: the empty string, bits, variables, calls, and bits before those.
        ("define e v0 v1\n", define(e(), v(0), v(1))),
        ("define 0 1 0110\n", define(bits("0", e()), bits("1", e()), bits("0110", e()))),
        ("define 01.v2 10.f3 e v4 e\n", {
            define(bits("01", v(2)), bits("10", f(3, e(), v(4))), e())
        }),
        ("define f5 f6 v7 v8 v9 e e\n", define(f(5, f(6, v(7), v(8)), v(9)), e(), e())),
        ("define f5 v7 f6 v8 v9 e e\n", define(f(5, v(7), f(6, v(8), v(9))), e(), e())),
        // Numbers.
        ("define v10 v205 v4294967295\n", define(v(10), v(205), v(u32::MAX))),
        // Paths, with and without an equation, of each kind.
        ("rewrite e S\n", rewrite(e(), &[S], None)),
        ("rewrite e AB\n", rewrite(e(), &[A, B], None)),
        ("rewrite e BSA f0@e\n", rewrite(e(), &[B, S, A], Some(Fn(0, Case::E)))),
        ("rewrite e A f1@0\n", rewrite(e(), &[A], Some(Fn(1, Case::Zero)))),
        ("rewrite e A f1@1\n", rewrite(e(), &[A], Some(Fn(1, Case::One)))),
        ("rewrite e A t12\n", rewrite(e(), &[A], Some(Thm(12)))),
        // Facts: a call and a function's equation start the same way.
        ("rewrite f1 e e B\n", rewrite(f(1, e(), e()), &[B], None)),
        ("rewrite f1@0 B\n", Command::Rewrite(Fact::Eqn(Fn(1, Case::Zero)), vec![B], None)),
        ("rewrite t0 B\n", Command::Rewrite(Fact::Eqn(Thm(0)), vec![B], None)),
        ("induct f1 v2 0 t3 f4@1 e\n", {
            let facts = [Fact::Eqn(Thm(3)), Fact::Eqn(Fn(4, Case::One)), Fact::Term(e())];
            Command::Induct(1, v(2), bits("0", e()), facts)
        }),
        ("qed t0 v1 e\n", Command::Qed(Thm(0), v(1), e())),
        ("qed f1@e e v1\n", Command::Qed(Fn(1, Case::E), e(), v(1))),
    ] {
        let program = [command];
        assert_eq!(print(&program), text);
        assert_eq!(parse(text).unwrap(), program, "{text}");
    }
}

#[test]
fn non_canonical_text_is_rejected() {
    let line = "define v1 0.f0 v0 v1 1.f0 v0 v1";
    for bad in [
        line.to_string(),                       // no final line feed
        format!("{line}\n\n"),                  // an extra line feed
        format!("{line} \n"),                   // trailing space
        format!(" {line}\n"),                   // leading space
        line.replace(" 0.f0", "  0.f0") + "\n", // two spaces
        line.replace("v1 ", "v01 ") + "\n",     // leading zero
        "define 0e e e\n".into(),               // e after bits
        "define 0.e e e\n".into(),              // dot before e
        "define 0. e e\n".into(),               // nothing after a dot
        "define .v1 e e\n".into(),              // dot without bits
        "define e e\n".into(),                  // too few terms
        "define e e e e\n".into(),              // too many terms
        "define\te e e\n".into(),               // a tab
        "define e e e ; comment\n".into(),      // a comment
        "rewrite e B f0@2\n".into(),            // no such case
        "rewrite e AX\n".into(),                // not a path
        "qed t0 v4294967296 e\n".into(),        // an index of 33 bits
        "Define e e e\n".into(),                // not a keyword
    ] {
        assert!(parse(&bad).is_err(), "accepted {bad:?}");
    }
}

#[test]
fn random_programs_round_trip() {
    let mut rng = Rng(0x5eed_b100);
    for _ in 0..500 {
        let commands = rng.program(5);
        let text = print(&commands);
        assert_eq!(parse(&text).unwrap(), commands, "{text}");
        assert_eq!(decode(&encode(&commands)).unwrap(), commands);
    }
}

#[test]
fn damaged_text_is_rejected_or_means_what_it_says() {
    // Every kind of atom, with each byte dropped, doubled, or changed.
    let sample = "\
define e 01 1.v205
rewrite f12 0 e BS f3@1
rewrite f4@0 A
rewrite t7 BA t10
induct f1 v1 f0 1.f9 e v1 e t0 f2@e 0
qed t3 e 10
";
    let others = " 0129evft@.AS\n\0";
    let mut accepted = 0;
    for (i, c) in sample.char_indices() {
        let other = others.as_bytes()[i % others.len()] as char;
        for middle in [String::new(), format!("{c}{c}"), other.into(), format!("{other}{c}")] {
            let text = format!("{}{middle}{}", &sample[..i], &sample[i + 1..]);
            if let Ok(program) = parse(&text) {
                assert_eq!(print(&program), text);
                accepted += 1;
            }
        }
    }
    // It has to happen both ways to mean anything.
    let damaged = 4 * sample.len();
    assert!((damaged / 20..damaged / 2).contains(&accepted), "{accepted} of {damaged}");
}

#[test]
fn long_atoms() {
    // Bits and paths can have any length, and these are the longest others.
    let long = "01".repeat(300);
    for text in [
        format!("define {long} {long}.v4294967295 {long}.f0 e e\n"),
        format!("rewrite f4294967295@1 A{}\n", "BS".repeat(300)),
        format!("rewrite t4294967295 BSSSSSSSSSSSSSSSSSSSS f4294967295@e\n"),
    ] {
        assert_eq!(print(&parse(&text).unwrap()), text);
    }
    // Numbers of thousands of digits, in one piece or not, are rejected without
    // working them out, which would take all time and memory. Some only look like
    // bits, until the parser expects a number there.
    let nines = "9".repeat(20_000);
    let ones = "1".repeat(20_000);
    for line in [
        format!("define v{nines} e e"),
        format!("define {} e e", "v1234567890x".repeat(2000)),
        format!("define {nines} e e"),
        format!("qed {ones} e e"),
        format!("induct {ones} e e e e e"),
        format!("rewrite e B {ones}"),
    ] {
        let start = std::time::Instant::now();
        let error = parse(&format!("define e e e\n{line}\n")).unwrap_err();
        assert!(error.contains("line 2"), "{error}");
        assert!(start.elapsed().as_secs() < 5, "{:?} for {}", start.elapsed(), &line[..12]);
    }
    // The largest index is a number, and the next one isn't, though its lowest 32
    // bits are another one.
    let line = |n: &str| format!("define v{n} e e\n");
    assert_eq!(print(&parse(&line("4294967295")).unwrap()), line("4294967295"));
    for n in ["4294967296", "4294967301", "42949672960", "18446744073709551616"] {
        assert!(parse(&line(n)).is_err(), "{n}");
    }
}
