//! The Rust parser agrees with the proof's recognizer and reader, on what is
//! canonical ASCII and on what it means.
//!
//! The Rust parser isn't trusted: `certify` checks what it says. But if it
//! rejected canonical text, or misread it, that text couldn't be used. The
//! proof shows that the Bloop functions do neither, so this compares them.

use bloop::{Checker, Command, Eqn, Fact, Step, Tail, Term, decode, encode};
use bloop_ascii::{PRINTER, parse, spell};
use bloop_proofs::canonical::prove;
use std::sync::LazyLock;

/// The proof, generated once for every test here.
static PROOF: LazyLock<Vec<Command>> = LazyLock::new(prove);

/// Runs Bloop functions, by having a checker normalize calls of them.
struct Bloop {
    checker: Checker,
    read: u32,
    recognize: u32,
    theorems: u32,
}

impl Bloop {
    fn new(proof: &[Command]) -> Bloop {
        let mut checker = Checker::default();
        let mut stated = Vec::new();
        for cmd in proof {
            match cmd {
                Command::Define(_) => checker.run(cmd).unwrap(),
                Command::Qed(_, left, right) => stated.push([left, right]),
                _ => {}
            }
        }
        // The third theorem is about `recognize (print x)`, and the fourth
        // says that `recognize t` implies `print (read t) = t`.
        let call = |t: &Term| match &t.tail {
            Tail::Call(f, a, b) => (*f, (**a).clone(), (**b).clone()),
            _ => panic!("not a call: {t:?}"),
        };
        let (recognize, ..) = call(stated[2][0]);
        let (_, _, reprinted) = call(stated[3][0]);
        let (read, ..) = call(&call(&reprinted).1);
        Bloop { checker, read, recognize, theorems: 0 }
    }

    fn call(&mut self, f: u32, x: &[bool]) -> Vec<bool> {
        let call = Term::call(f, Term::literal(x.to_vec()), Term::e());
        self.checker.run(&Command::Rewrite(Fact::Term(call), vec![Step::B], None)).unwrap();
        let (_, mut value) = self.checker.statement(Eqn::Thm(self.theorems)).unwrap();
        self.checker.forget(self.theorems);
        self.theorems += 1;
        std::mem::take(&mut value.bits)
    }

    /// The bits of the program with this text, if it is canonical ASCII.
    fn parse(&mut self, text: &[u8]) -> Option<Vec<bool>> {
        let text: Vec<bool> =
            text.iter().flat_map(|byte| (0..8).map(move |i| byte >> i & 1 == 1)).collect();
        (self.call(self.recognize, &text) == [true]).then(|| self.call(self.read, &text))
    }
}

/// The program that the Rust parser finds, as its bits.
fn rust(text: &[u8]) -> Option<Vec<bool>> {
    std::str::from_utf8(text).ok().and_then(|text| parse(text).ok()).map(|p| encode(&p))
}

/// Every kind of atom, and a rewrite with and without an equation.
const SAMPLE: &str = "\
define e 01 1.v205
rewrite f12 0 e BS f3@1
rewrite f4@0 A
rewrite t7 BA t10
induct f1 v1 f0 1.f9 e v1 e t0 f2@e 0
qed t3 e 10
";

#[test]
fn the_rust_parser_agrees_with_bloop() {
    let mut bloop = Bloop::new(&PROOF);

    // Canonical text: the sample, the printer, and the start of a long proof.
    let long = spell(&encode(&PROOF[..2000])).unwrap();
    for text in ["", SAMPLE, PRINTER, &long] {
        let program = bloop.parse(text.as_bytes());
        assert!(program.is_some(), "Bloop rejects {:.40?}...", text);
        assert_eq!(rust(text.as_bytes()), program, "{text:.40?}...");
    }

    // Damaged text, most of it no longer canonical.
    let sample = SAMPLE.as_bytes();
    let mut canonical = 0;
    for i in 0..sample.len() {
        let (before, after) = (&sample[..i], &sample[i + 1..]);
        // The byte is dropped, doubled, or replaced by one of these.
        let mut middles = vec![vec![], vec![sample[i]; 2]];
        let others = b" 0129evft@.AS\n\0\xff";
        middles.push(vec![others[i % others.len()]]);
        middles.push(vec![others[i * 7 % others.len()], sample[i]]);
        for middle in middles {
            let text = [before, &middle, after].concat();
            let program = bloop.parse(&text);
            canonical += u32::from(program.is_some());
            assert_eq!(rust(&text), program, "{:?}", String::from_utf8_lossy(&text));
        }
    }
    // The comparison needs both outcomes to mean anything.
    let damaged = 4 * sample.len() as u32;
    assert!((damaged / 20..damaged / 2).contains(&canonical), "{canonical} of {damaged}");
}

#[test]
fn numbers_have_no_limit_in_bloop() {
    // The one known difference: canonical ASCII has no largest number, but
    // the Rust parser, like the checker, stops at 32 bits.
    let mut bloop = Bloop::new(&PROOF);
    let (largest, too_large) = ("define v4294967295 e e\n", "define v4294967296 e e\n");
    assert_eq!(rust(largest.as_bytes()), bloop.parse(largest.as_bytes()));
    assert!(rust(largest.as_bytes()).is_some());
    let program = bloop.parse(too_large.as_bytes()).expect("it is canonical");
    assert!(decode(&program).is_err() && rust(too_large.as_bytes()).is_none());
}
