//! A proof, in Bloop, that the canonical ASCII printer never prints two
//! different programs as the same text.
//!
//! For all bitstrings x and y, if the text printed for x has no NUL byte, then
//! x and y print as the same text exactly when they are the same:
//!
//! ```text
//! and (nul_free (print x)) (equal (print x) (print y))
//!     = and (nul_free (print x)) (equal x y)
//! ```
//!
//! The printer prints a NUL for bits that aren't a well-formed program, and
//! canonical ASCII never contains one, so this says that a text is the
//! canonical form of at most one program.
//!
//! The proof defines a parser and shows that it undoes printing: a program
//! can be recovered from its text, so two programs with the same text are the
//! same. The parser is only a device of the proof. It is wrong about text that
//! the printer doesn't print, and nothing else uses it.
//!
//! The code here generates the proof, with the checker's help. None of it is
//! trusted: `the_printer_is_injective` checks the finished proof, and that
//! what it proves is the statement above, about the printer in this crate.

mod numerals;
mod parser;
mod printer;
mod prover;
mod strings;

use bloop::{Command, Eqn, Tail, Term, check_bits, encode};
use bloop_ascii::{PRINT, PRINTER, parse, print};
use prover::*;
use strings::{Strings, and, not, tagged, yes};

// The functions that `decimal.md` and `printer.md` describe.
const TAIL: u32 = 0;
const SUCC: u32 = 1;
const APP: u32 = 2;
const AND: u32 = 3;
const NOT: u32 = 4;
const NONEMPTY: u32 = 5;
const DROP: u32 = 6;
const ONES: u32 = 8;
const CARRY: u32 = 9;
const DOUBLE: u32 = 12;
const DIGITS: u32 = 13;
const BYTE: u32 = 14;
const TEXT: u32 = 15;
const DECIMAL: u32 = 16;
const STARTS0: u32 = 18;
const STARTS1: u32 = 19;
const EQUAL: u32 = 20;
const TAKE: u32 = 21;
const REVAPP: u32 = 22;
const PAIRS: u32 = 23;
const UNPAIR: u32 = 24;
const AFTER: u32 = 25;
const DISPATCH: u32 = 57;
const FINAL: u32 = 58;
const RUN: u32 = 59;

/// The definitions that the statement needs besides the printer's: whether x
/// has a 1, and whether the text t has no NUL.
///
/// `f62 t p` reads t a bit at a time, where p is the bits read so far of the
/// current byte. If the byte is complete with this bit, it must have a 1.
const NUL_TEST: &str = "\
define e f61 v0 e 1
define 1 \
f2 f3 f5 f6 111111 v1 e f3 f61 v1 e f62 v0 e f3 f4 f5 f6 111111 v1 e e f62 v0 0.v1 \
f2 f3 f5 f6 111111 v1 e f62 v0 e f3 f4 f5 f6 111111 v1 e e f62 v0 1.v1
";
const NUL_FREE: u32 = 62;

/// The two sides of the statement.
fn statement() -> [Term; 2] {
    let nul_free = one(NUL_FREE, &one(PRINT, &V0));
    let same_text = call(EQUAL, &one(PRINT, &V0), &one(PRINT, &V1));
    [and(&nul_free, &same_text), and(&nul_free, &call(EQUAL, &V0, &V1))]
}

/// The printer, the NUL test, and a proof of the statement.
fn proof() -> Vec<Command> {
    let definitions = parse(&format!("{PRINTER}{NUL_TEST}")).unwrap();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let n = numerals::Numerals::new(&mut p, s);
    numerals::nul_free_rules(&mut p, &n);
    let parser = parser::Parser::new(&mut p, n.value);
    let (undone, text, start) = printer::parsing_undoes_printing(&mut p, s, &n, &parser);
    let t = injective(&mut p, s, &parser, undone, &text, &start);
    p.qed(&t);
    p.finish(count)
}

/// From `parsing_undoes_printing`, the statement.
fn injective(
    p: &mut Prover,
    s: Strings,
    parser: &parser::Parser,
    undone: Thm,
    text: &Term,
    start: &Term,
) -> Thm {
    p.rule(undone);
    let equal = |a: &Term, b: &Term| call(EQUAL, a, b);
    let same = equal(&V0, &V1);
    p.both_rule(s.always, &V1, &equal(&V0, &V0), &yes(), &[]);
    p.both_rule(EQUAL, &V1, &and(&same, &yes()), &same, &[(1, 1)]);
    // If two strings are equal, one can replace the other.
    let f = p.define(|f| {
        let go = |starts, b| {
            let rest = call(f, &V0, &one(TAIL, &V1));
            and(&one(starts, &V1), &call(s.then, &rest, &lit(b, &E)))
        };
        [and(&not(&V1), &yes()), go(STARTS0, "0"), go(STARTS1, "1")]
    });
    let [l, r] = [V0, V1].map(|v| and(&same, &tagged(&v)));
    let replace = p.both(f, &V1, &l, &r, &[(1, 1)]);

    let texts = [V0, V1].map(|v| subst(text, &[(0, v)]));
    let nul_free = one(NUL_FREE, &texts[0]);
    let same_text = equal(&texts[0], &texts[1]);
    let replace_text = p.inst(&replace, &[(0, texts[0].clone()), (1, texts[1].clone())]);

    // If the texts are the same, without a NUL, then so are the programs:
    // both sides of `replace_text`, parsed.
    let parsed = and(&one(NUL_FREE, &HOLE), &tagged(&parser.parse(&HOLE, start)));
    let t = given(p, &replace_text, &parsed, &[]);
    let no_nul = given(p, &replace_text, &one(NUL_FREE, &HOLE), &[]);
    let no_nul = p.sym(&no_nul);
    let no_nul = p.within(&and(&HOLE, &tagged(&V1)), &no_nul);
    let no_nul = p.simplify(&no_nul);
    let t = p.trans(&t, &no_nul);
    let condition = and(&same_text, &nul_free);
    let [l, r] = [V0, V1].map(|v| p.simp(&and(&condition, &tagged(&v))));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    let t = p.trans(&t, &r);
    let forward = given(p, &t, &equal(&V2, &HOLE), &[(2, V0)]);
    // If the programs are the same, then so are the texts.
    let text_of_hole = subst(text, &[(0, HOLE)]);
    let backward = given(p, &replace, &equal(&V2, &text_of_hole), &[(2, texts[0].clone())]);
    let backward = p.sym(&backward);

    // Put together, after swapping conditions.
    let l = and(&V0, &and(&V1, &yes()));
    let r = and(&V1, &and(&V0, &yes()));
    let swap = p.prove(&l, &r, &[(0, 1), (1, 1)]);
    let swapped = |p: &mut Prover, a: &Term, b: &Term| {
        let t = p.inst(&swap, &[(0, a.clone()), (1, b.clone())]);
        p.simplify(&t)
    };
    let t = swapped(p, &nul_free, &same_text);
    let t = p.trans(&t, &forward);
    let u = swapped(p, &same_text, &nul_free);
    let u = p.within(&and(&HOLE, &same), &u);
    let u = p.simplify(&u);
    let t = p.trans(&t, &u);
    let u = swapped(p, &same_text, &same);
    let u = p.trans(&u, &backward);
    let u = p.within(&and(&nul_free, &HOLE), &u);
    let t = p.trans(&t, &u);

    // Say it with the printer itself.
    let [l, r] = statement().map(|side| p.simp(&side));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    p.trans(&t, &r)
}

/// From `and g 1.u = and g 1.w`, `and g c(u) = and g c(w)`, where `c` marks
/// the places with `HOLE`. It may use v2, which then gets a value in `s`.
fn given(p: &mut Prover, t: &Thm, c: &Term, s: &[(u32, Term)]) -> Thm {
    let at = |z: &Term| subst(c, &[(9, one(TAIL, z))]);
    let inside = p.induct(AND, &at(&V1), &and(&V0, &at(&and(&V0, &V1))), &[]);
    let (Tail::Call(_, g, u), Tail::Call(_, _, w)) = (&t.l.tail, &t.r.tail) else {
        panic!("not an implication: {}", show(&t.l))
    };
    let [a, b] = [u, w].map(|z| {
        p.inst(&inside, &[&[(0, (**g).clone()), (1, (**z).clone())], s].concat())
    });
    let t = p.within(&subst(&and(g, &at(&HOLE)), s), t);
    let t = p.trans(&a, &t);
    let b = p.sym(&b);
    let t = p.trans(&t, &b);
    p.simplify(&t)
}

#[test]
fn the_printer_is_injective() {
    let proof = proof();
    // It is about this crate's printer, and the NUL test above...
    let definitions = parse(&format!("{PRINTER}{NUL_TEST}")).unwrap();
    assert_eq!(proof[..definitions.len()], definitions);
    // ...it states what it should...
    let Some(Command::Qed(Eqn::Thm(_), l, r)) = proof.last() else { panic!("no qed") };
    assert_eq!([l.clone(), r.clone()], statement());
    // ...and it is right.
    let program = encode(&proof);
    check_bits(&program).unwrap();

    let defines = proof.iter().filter(|cmd| matches!(cmd, Command::Define(_))).count();
    eprintln!("{} commands, {defines} definitions, {} KB", proof.len(), program.len() / 8192);
    if let Ok(path) = std::env::var("PROOF") {
        std::fs::write(path, print(&proof).unwrap()).unwrap();
    }
}

#[test]
fn the_nul_test_is_right() {
    let mut p = Prover::new(parse(&format!("{PRINTER}{NUL_TEST}")).unwrap());
    let characters = (0..128).map(|c| char::from(c).to_string());
    // The second of these has 13 zeros in a row, but in two bytes.
    let texts = ["", "\u{1}@", "define e e e\n", "define\0", "\0define", "a\0b", "\u{1}\0@"];
    for text in characters.chain(texts.map(String::from)) {
        let t = p.simp(&one(NUL_FREE, &lit(&parser::ascii(&text), &E)));
        assert_eq!(t.r, if text.contains('\0') { E } else { yes() }, "{text:?}");
    }
}
