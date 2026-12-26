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
mod numerals;
mod parser;
mod printer;
mod statement;

use crate::inverse::{given, injective_from_left_inverse};
use crate::strings::{Strings, and, yes};
use bloop::{Command, Tail, Term};
use bloop_ascii::functions::{EQUAL, NUL_FREE, PARSE, PRINT, READ, TAIL, UNPAIR};
use bloop_ascii::symbols::INDEX_BITS;
use bloop_prove::*;

pub use statement::{check, check_text};
use statement::{definitions, injective_statement};

/// The proof: the printer, the NUL test, and the proofs of all five theorems, each
/// ending in a `qed`.
pub fn prove() -> Vec<Command> {
    let (definitions, accept) = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let test = call(NUL_FREE, &V0, &V1);
    p.both_rule(NUL_FREE, &V1, &and(&test, &yes()), &test, &[(1, 8)]);
    let (inverse, domain, joining) = p.with_local_rules(|p| prove_printer_laws(p, s, accept));
    // None of the printer, parser or decimal rules escape prove_printer_laws.
    prove_parser(&mut p, &inverse);
    let t = injective_from_left_inverse(&mut p, PRINT, NUL_FREE, READ, &inverse);
    let [l, r] = injective_statement();
    assert_eq!((&*t.l, &*t.r), (&l, &r));
    p.qed(&t);
    p.qed(&domain);
    p.qed(&joining);
    p.finish(count).program
}

/// Whether a term is what a number has after `INDEX_BITS` bits, given its top
/// bit: the tail of the tail, and so on, of the others, which are v's.
fn is_too_long(t: &Term) -> bool {
    let mut atoms = t.atoms().skip_while(|t| matches!(t.tail, Tail::Call(TAIL, ..)));
    let others = atoms.next().is_some_and(|t| match &t.tail {
        Tail::Call(UNPAIR, code, state) => {
            matches!(code.tail, Tail::Var(_)) && code.bits.is_empty() && **state == E
        }
        _ => false,
    });
    let tails = t.atoms().take_while(|t| matches!(t.tail, Tail::Call(TAIL, ..)));
    others && tails.count() == INDEX_BITS - 1
}

fn prove_printer_laws(p: &mut Prover, s: Strings, accept: u32) -> (Thm, Thm, Thm) {
    p.split_on(is_too_long);
    let n = numerals::Numerals::new(p, s);
    n.read_digits(p, |t, _| one(NUL_FREE, t));
    numerals::decimal_is_nul_free(p);
    let (undone, start) = printer::parsing_undoes_printing(p, s, &n);

    // Say that with the reader itself, whose state is only its own.
    p.rule(undone);
    p.prove_rule(&one(READ, &V0), &parser::read_from(&V0, &start), &[(0, 1)]);
    let text = one(PRINT, &V0);
    let clean = one(NUL_FREE, &text);
    let [l, r] = [and(&clean, &one(READ, &text)), and(&clean, &V0)];
    let inverse = p.prove(&l, &r, &[]);
    let domain = printer::domain(p, accept);
    let joining = printer::joining(p, s);
    (inverse, domain, joining)
}

/// Proves that the parser is complete and sound. It uses the reader, which
/// undoes the printer: it prints what it read, and compares.
fn prove_parser(p: &mut Prover, inverse: &Thm) {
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
