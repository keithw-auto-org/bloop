//! Theorems about the canonical ASCII printer for arbitrary bitstrings.
//!
//! **Printing has an inverse:** there is a Bloop function, `read`, that gives
//! back the program from its text.
//!
//! ```text
//! and (nul_free (print x)) (read (print x)) = and (nul_free (print x)) x
//! ```
//!
//! **The printer is injective:** two programs have the same text exactly when
//! they are the same. This follows from the first.
//!
//! ```text
//! and (nul_free (print x)) (equal (print x) (print y))
//!     = and (nul_free (print x)) (equal x y)
//! ```
//!
//! **Canonical text** is recognized by a Bloop function C that tests
//! NUL-freedom and compares the reprinted candidate with its input.
//! We prove C(print x) = nul_free(print x) and, under C(t), print(read t) = t.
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
//! `read` is a parser made for this proof. It is right about text that the
//! printer prints without NUL. Only C checks the spelling of arbitrary input.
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
use bloop_ascii::functions::{EQUAL, PRINT, TAIL, UNPAIR};
use bloop_ascii::symbols::INDEX_BITS;
use bloop_prove::*;

pub use statement::{check, check_text};
use statement::{NUL_FREE, definitions, injective_statement, inverse_statement};

/// The proof: the printer, the NUL test, and the proofs of all six theorems, each
/// ending in a `qed`.
pub fn prove() -> Vec<Command> {
    let (definitions, accept) = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let test = call(NUL_FREE, &V0, &V1);
    p.both_rule(NUL_FREE, &V1, &and(&test, &yes()), &test, &[(1, 8)]);
    let (read, inverse, domain, joining) = p.with_local_rules(|p| prove_printer_laws(p, s, accept));
    p.qed(&inverse);

    // None of the printer, parser or decimal rules escape prove_printer_laws.
    let t = injective_from_left_inverse(&mut p, PRINT, NUL_FREE, read, &inverse);
    let [l, r] = injective_statement();
    assert_eq!((&*t.l, &*t.r), (&l, &r));
    p.qed(&t);
    prove_recognizer(&mut p, read, &inverse);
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

fn prove_printer_laws(p: &mut Prover, s: Strings, accept: u32) -> (u32, Thm, Thm, Thm) {
    p.split_on(is_too_long);
    let n = numerals::Numerals::new(p, s);
    n.read_digits(p, |t, _| one(NUL_FREE, t));
    numerals::decimal_is_nul_free(p);
    let parser = parser::Parser::new(p, s, n.value);
    let (undone, start) = printer::parsing_undoes_printing(p, s, &n, &parser);

    // Give the inverse a unary interface independent of the parser's state.
    p.rule(undone);
    let read = p.define(|_| [E, lit("0", &V0), lit("1", &V0)].map(|t| parser.parse(&t, &start)));
    p.prove_rule(&one(read, &V0), &parser.parse(&V0, &start), &[(0, 1)]);
    let [l, r] = inverse_statement(read);
    let inverse = p.prove(&l, &r, &[]);
    let domain = printer::domain(p, accept);
    let joining = printer::joining(p, s);
    (read, inverse, domain, joining)
}

fn prove_recognizer(p: &mut Prover, read: u32, inverse: &Thm) {
    let recognize = p.define(|_| statement::recognizer(read));
    p.prove_rule(&one(recognize, &V0), &statement::canonical(read, &V0), &[(0, 1)]);

    // Apply "reprint and compare with the original" under the NUL guard.
    let original = one(PRINT, &V0);
    let compare = call(EQUAL, &one(PRINT, &HOLE), &V2);
    let round_trip = given(p, inverse, &compare, &[(2, original)]);
    let [l, r] = statement::complete_statement(recognize);
    let expand = p.simp(&l);
    let complete = p.trans(&expand, &round_trip);
    assert_eq!(*complete.r, r);
    p.qed(&complete);

    // Equality permits replacement. Add the NUL guard to both sides.
    let replace = p.replace();
    let reprinted = one(PRINT, &one(read, &V0));
    let same = p.inst(&replace, &[(0, reprinted), (1, V0)]);
    let clean = one(NUL_FREE, &V0);
    let guarded = p.within(&and(&clean, &HOLE), &same);
    let [l, r] = statement::sound_statement(read, recognize).map(|side| p.simp(&side));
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
