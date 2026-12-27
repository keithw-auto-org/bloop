//! Theorems about the canonical ASCII printer for arbitrary bitstrings.
//!
//! **Parsing is right:** there is a Bloop function, `parse`, that gives a 1 and
//! then the program for every text that the printer prints without NUL. And
//! whatever it accepts, for any text at all, is printed as that text again.
//!
//! ```text
//! parse (print x) = and (nul_free (print x)) 1.x
//! and (parse t) (print (tail (parse t))) = and (parse t) t
//! ```
//!
//! **The printer is injective:** two programs have the same text exactly when
//! they are the same.
//!
//! ```text
//! and (nul_free (print x)) (equal (print x) (print y))
//!     = and (nul_free (print x)) (equal x y)
//! ```
//!
//! **Binary syntax** is specified in `grammar`. We prove
//! accept(x, Cmd) = nul_free(print x) on all bitstrings. This checks
//! syntax, including canonical indices and nonempty paths. Proof validity
//! is a separate question.
//!
//! **Joining:** the text of x is followed by that of whatever comes after x,
//! so a program can be printed one command at a time.
//!
//! ```text
//! and (nul_free (print x)) (print (append x y))
//!     = and (nul_free (print x)) (append (print x) (print y))
//! ```
//!
//! The proof has a reader, which undoes the printer but is careless about other
//! text. `parse` prints what it reads and compares that with its input.
//!
//! The code here generates the proof, and none of it is trusted. `check` says
//! what a certificate has to be, and only it, the checker, and the printer
//! matter for whether to believe the theorems.

mod grammar;
mod bounded;
pub(crate) mod numerals;
mod parser;
pub(crate) mod printer;
mod statement;

use crate::inverse::{given, injective_from_left_inverse};
use crate::strings::{Strings, and, app, yes};
use bloop::{Command, Tail, Term};
use bloop_ascii::functions::{EQUAL, NUL_FREE, PARSE, PRINT, READ, TAIL, UNPAIR};
use bloop_ascii::symbols::INDEX_BITS;
use bloop_prove::*;

pub use statement::claims;
use statement::{definitions, injective_statement};

/// The proof: the printer, the NUL test, and the proofs of all six theorems, each
/// ending in a `qed`.
pub fn prove() -> Vec<Command> {
    let (definitions, accept) = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let test = call(NUL_FREE, &V0, &V1);
    p.both_rule(NUL_FREE, &V1, &and(&test, &yes()), &test, &[(1, 8)]);
    let (inverse, domain, joining, clean) =
        p.with_local_rules(|p| prove_printer_laws(p, s, accept));
    // None of the printer, parser or decimal rules escape prove_printer_laws.
    let complete = prove_parser(&mut p, &inverse);
    let t = injective_from_left_inverse(&mut p, PRINT, NUL_FREE, READ, &inverse);
    let [l, r] = injective_statement();
    assert_eq!((&*t.l, &*t.r), (&l, &r));
    p.qed(&t);
    p.qed(&domain);
    p.qed(&joining);
    prove_parse_joining(&mut p, &complete, &joining, &clean);
    p.finish(count).program
}

/// Whether a term is what a number has after `INDEX_BITS` bits, given its top
/// bit: the tail of the tail, and so on, of the others, which are v's.
pub(crate) fn is_too_long(mut t: &Tail) -> bool {
    let mut tails = 0;
    while let Tail::Call(TAIL, x, _) = t {
        if !x.bits.is_empty() {
            return false;
        }
        (t, tails) = (&x.tail, tails + 1);
    }
    let others = match t {
        Tail::Call(UNPAIR, code, state) => {
            matches!(code.tail, Tail::Var(_)) && code.bits.is_empty() && **state == E
        }
        _ => false,
    };
    others && tails == INDEX_BITS - 1
}

fn prove_printer_laws(p: &mut Prover, s: Strings, accept: u32) -> (Thm, Thm, Thm, Thm) {
    p.split_on(is_too_long);
    let n = numerals::Numerals::new(p, s);
    let short = bounded::keeps_enough(p, &n);
    n.read_digits(p, |t, _| one(NUL_FREE, t));
    numerals::decimal_is_nul_free(p);
    let (undone, start) = printer::parsing_undoes_printing(p, s, &n, short);

    // Say that with the reader itself, whose state is only its own.
    p.rule(undone);
    p.prove_rule(&one(READ, &V0), &parser::read_from(&V0, &start), &[(0, 1)]);
    let text = one(PRINT, &V0);
    let clean = one(NUL_FREE, &text);
    let [l, r] = [and(&clean, &one(READ, &text)), and(&clean, &V0)];
    let inverse = p.prove(&l, &r, &[]);
    let domain = printer::domain(p, accept);
    let joining = printer::joining(p, s);
    let clean = p.with_local_rules(|p| printer::clean_together(p, s));
    (inverse, domain, joining, clean)
}

/// Proves that the parser is complete and sound. It uses the reader, which
/// undoes the printer: it prints what it read, and compares.
fn prove_parser(p: &mut Prover, inverse: &Thm) -> Thm {
    let clean = |t: &Term| one(NUL_FREE, t);
    let same = |t: &Term| call(EQUAL, &one(PRINT, &one(READ, t)), t);
    let parsed = and(&and(&clean(&V0), &same(&V0)), &one(READ, &V0).after([true]));
    p.prove_rule(&one(PARSE, &V0), &parsed, &[(0, 1)]);

    // For a text that the printer prints, reading it gives x.
    let text = one(PRINT, &V0);
    let result = and(&call(EQUAL, &one(PRINT, &HOLE), &V2), &HOLE.after([true]));
    let read_back = given(p, inverse, &result, &[(2, text)]);
    let [l, r] = statement::complete_statement();
    let l = p.simp(&l);
    let complete = p.trans(&l, &read_back);
    assert_eq!(*complete.r, r);
    p.qed(&complete);

    // For any text, if printing gives it back, then it can replace that.
    let printed = one(PRINT, &one(READ, &V0));
    let replaced = p.replace();
    let replaced = p.inst(&replaced, &[(0, printed), (1, V0)]);
    let guarded = p.within(&and(&clean(&V0), &HOLE), &replaced);
    // Once a text is accepted, what was read can be printed without asking
    // again whether it is.
    let accepted = |t: &Term| and(&V0, &and(&V1, t));
    let l = accepted(&one(PRINT, &accepted(&V2)));
    p.prove_rule(&l, &accepted(&one(PRINT, &V2)), &[(0, 1), (1, 1)]);
    let [l, r] = statement::sound_statement().map(|side| p.simp(&side));
    let t = p.trans(&l, &guarded);
    let r = p.sym(&r);
    let sound = p.trans(&t, &r);
    p.qed(&sound);
    complete
}

/// Proves that two texts that are parsed can be parsed together.
fn prove_parse_joining(p: &mut Prover, complete: &Thm, joining: &Thm, clean: &Thm) {
    let nul_free = |t: &Term| one(NUL_FREE, t);
    let parse = |t: &Term| one(PARSE, t);
    let (v2, v3, v4) = (Term::var(2), Term::var(3), Term::var(4));

    // For two programs x and y, the text of both is parsed as both.
    let programs = app(&V0, &V1).after([true]);
    let print = |t: &Term| one(PRINT, t);
    let both = p.inst(complete, &[(0, app(&V0, &V1))]);
    let both = p.within(&and(&nul_free(&print(&V0)), &HOLE), &both);
    let apart = given(p, joining, &parse(&HOLE), &[]);
    let whole = given(p, clean, &and(&HOLE, &v2), &[(2, programs)]);
    let texts = chain(p, &[(&apart, true), (&both, false), (&whole, false)]);

    // Now for two texts, v0 and v1, that are what printing their programs gives.
    let (x, y) = (one(READ, &V0), one(READ, &V1));
    let texts = p.inst(&texts, &[(0, x.clone()), (1, y.clone())]);
    let replaced = p.replace();
    let mut replaced = |t: &Term, program: &Term| {
        p.inst(&replaced, &[(0, print(program)), (1, t.clone())])
    };
    let (first, second) = (replaced(&V0, &x), replaced(&V1, &y));
    let same = |program: &Term, t: &Term| call(EQUAL, &print(program), t);
    let (first_same, second_same) = (same(&x, &V0), same(&y, &V1));
    let programs = app(&x, &y).after([true]);
    // Before and after, in either text.
    let before = |a: &Term, b: &Term| and(&nul_free(a), &parse(&app(a, b)));
    let after = |a: &Term, b: &Term, t: &Term| and(&nul_free(a), &and(&nul_free(b), t));
    let within_first = |p: &mut Prover, t: &Thm| p.within(&and(&first_same, &HOLE), t);
    let under = [(2, print(&y)), (3, second_same.clone()), (4, programs.clone())];
    let steps = [
        given(p, &second, &before(&v2, &HOLE), &[(2, V0)]),
        given(p, &first, &and(&v3, &before(&HOLE, &v2)), &under),
        p.within(&and(&first_same, &and(&second_same, &HOLE)), &texts),
        given(p, &first, &and(&v3, &after(&HOLE, &v2, &v4)), &under),
        given(p, &second, &after(&v2, &HOLE, &v4), &[(2, V0), (4, programs)]),
    ];
    let steps = [within_first(p, &steps[0]), steps[1].clone(), steps[2].clone(), steps[3].clone(),
        within_first(p, &steps[4])];
    let t = chain(p, &[
        (&steps[0], true), (&steps[1], true), (&steps[2], false), (&steps[3], false), (&steps[4], false),
    ]);

    // The conditions can be in any order, and more than once.
    let order = |t: &Term| and(&V0, &and(&V1, &and(&v2, &and(&v3, t))));
    let other = |t: &Term| and(&v2, &and(&V1, &and(&v3, &and(&V0, t))));
    let splits = [(0, 1), (1, 1), (2, 1), (3, 1)];
    let there = p.prove(&order(&v4), &other(&v4), &splits);
    let back = p.prove(&other(&and(&v2, &v4)), &order(&v4), &splits);
    let conditions = [
        (0, nul_free(&V0)), (1, first_same), (2, nul_free(&V1)), (3, second_same),
    ];
    let with = |p: &mut Prover, t: &Thm, last: Term| {
        p.inst(t, &[&conditions[..], &[(4, last)], &[(5, y.clone())]].concat())
    };
    // And they needn't be repeated in what they are for.
    let v5 = Term::var(5);
    let parsed = app(&and(&V0, &and(&V1, &v4.clone().after([true]))), &and(&v2, &and(&v3, &v5)));
    let once = p.prove(&order(&parsed), &order(&app(&v4, &v5).after([true])), &splits);
    let once = with(p, &once, x.clone());
    let there = with(p, &there, parse(&app(&V0, &V1)));
    let back = with(p, &back, app(&x, &y).after([true]));
    let t = p.within(&and(&nul_free(&V1), &HOLE), &t);
    let t = chain(p, &[(&there, false), (&t, false), (&back, false), (&once, true)]);
    let [l, r] = statement::parse_joining_statement().map(|side| p.simp(&side));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    let t = p.trans(&t, &r);
    p.qed(&t);
}

/// Joins equations, each turned around if so marked, once both sides of each are
/// simplified.
fn chain(p: &mut Prover, steps: &[(&Thm, bool)]) -> Thm {
    let mut steps = steps.iter().map(|&(t, back)| (t, back));
    let mut one = |p: &mut Prover| {
        steps.next().map(|(t, back)| {
            let t = if back { p.sym(t) } else { t.clone() };
            p.simplify(&t)
        })
    };
    let mut all = one(p).expect("there is a step");
    while let Some(t) = one(p) {
        all = p.trans(&all, &t);
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_nul_test_is_right() {
        let mut p = Prover::new(definitions().0);
        // A full nonzero byte resets the scanner on an arbitrary suffix.
        // Removing the final append of e needs only this one lemma.
        let append = p.induct(bloop_ascii::functions::APPEND, &E, &V0, &[]);
        p.rule(append);
        for byte in 0..=u8::MAX {
            let text = V0.after((0..8).map(|i| (byte >> i) & 1 == 1));
            let t = p.simp(&one(NUL_FREE, &text));
            let expected = if byte == 0 { E } else { one(NUL_FREE, &V0) };
            assert_eq!(*t.r, expected, "byte {byte}");
        }
        for len in 0..8 {
            for word in 0..(1u8 << len) {
                let text = E.after((0..len).map(|i| (word >> i) & 1 == 1));
                assert_eq!(*p.simp(&one(NUL_FREE, &text)).r, yes());
            }
        }
        // The second of these has 13 zeros in a row, but in two bytes.
        let texts = ["", "\u{1}@", "define e e e\n", "define\0", "\0define", "a\0b", "\u{1}\0@"];
        for text in texts {
            let t = p.simp(&one(NUL_FREE, &lit(&parser::ascii(text), &E)));
            let expected = if text.contains('\0') { E } else { yes() };
            assert_eq!(*t.r, expected, "{text:?}");
        }
    }
}
