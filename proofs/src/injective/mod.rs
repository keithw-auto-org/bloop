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
//! The printer prints a NUL for bits that aren't a well-formed program, and
//! canonical ASCII never contains one, so a text is the canonical form of at
//! most one program.
//!
//! `read` is a parser made for this proof. It is right about text that the
//! printer prints. About any other text it says nothing, not even that the
//! text is wrong, so it is not a way to check canonical ASCII.
//!
//! The code here generates the proof, and none of it is trusted. `check` says
//! what a certificate has to be, and only it, the checker, and the printer
//! matter for whether to believe the theorems.

mod numerals;
mod parser;
mod printer;

use crate::inverse::{given, injective_from_left_inverse};
use crate::strings::{Strings, and, yes};
use bloop::Command;
use bloop_ascii::functions::{EQUAL, PRINT};
use bloop_prove::*;

mod statement;
pub use statement::{check, check_text};
use statement::{NUL_FREE, definitions, injective_statement, inverse_statement};

/// The proof: the printer, the NUL test, and the proofs of all four theorems, each
/// ending in a `qed`.
pub fn prove() -> Vec<Command> {
    let definitions = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let test = call(NUL_FREE, &V0, &V1);
    p.both_rule(NUL_FREE, &V1, &and(&test, &yes()), &test, &[(1, 8)]);
    let (read, inverse) = p.with_local_rules(|p| prove_inverse(p, s));
    p.qed(&inverse);

    // None of the printer, parser or decimal rules escape prove_inverse.
    let t = injective_from_left_inverse(&mut p, PRINT, NUL_FREE, read, &inverse);
    let [l, r] = injective_statement();
    assert_eq!((&*t.l, &*t.r), (&l, &r));
    p.qed(&t);
    prove_recognizer(&mut p, read, &inverse);
    p.finish(count).program
}

fn prove_inverse(p: &mut Prover, s: Strings) -> (u32, Thm) {
    let n = numerals::Numerals::new(p, s);
    n.read_digits(p, |t, _| one(NUL_FREE, t));
    let parser = parser::Parser::new(p, n.value);
    let (undone, start) = printer::parsing_undoes_printing(p, s, &n, &parser);

    // Give the inverse a unary interface independent of the parser's state.
    p.rule(undone);
    let read = p.define(|_| [E, lit("0", &V0), lit("1", &V0)].map(|t| parser.parse(&t, &start)));
    p.prove_rule(&one(read, &V0), &parser.parse(&V0, &start), &[(0, 1)]);
    let [l, r] = inverse_statement(read);
    (read, p.prove(&l, &r, &[]))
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
        let mut p = Prover::new(definitions());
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
