//! A proof about canonical ASCII: that it's a layer.
//!
//! These are the five equations that every layer needs, for its own functions. See
//! `bloop/src/layer.rs` for what they are for.
//!
//! ```text
//! and (well_formed x) (parse (print x)) = and (well_formed x) x
//! and (well_formed x) (tokenize (print x)) = and (well_formed x) (print x)
//! and (well_formed x) (canonicalize x) = and (well_formed x) (lift (lower x))
//! and (well_formed x) (lower (canonicalize x)) = and (well_formed x) (lower x)
//! and (well_formed x) (well_formed (canonicalize x)) = and (well_formed x) 1
//! ```
//!
//! The others say little here, since `tokenize`, `canonicalize`, `lower` and `lift` do
//! nothing.
//! The first is most of the work. It's proved that the parser undoes the printer unless
//! that rejects its input, which it does by printing a NUL, and that it rejects exactly
//! what isn't well-formed.
//!
//! The code here generates the proof, and none of it is trusted. `ProvedLayer` says
//! what has to be proved, and checks it.

mod bounded;
mod numerals;
mod parser;
mod printer;

use crate::strings::{Strings, and, yes};
use bloop::{Command, Eqn, Tail, Term};
use bloop_ascii::functions::{
    ASCII_PARSE, ASCII_PRINT, ASCII_WELL_FORMED, NUL_FREE, SAME, TAIL, UNPAIR, WELL_FORMED_FROM,
};
use bloop_ascii::symbols::{INDEX_BITS, Sym::Cmd};
use bloop_prove::*;

/// The proof: the definitions of the layer's functions, the proofs of the equations,
/// and a `qed` for each.
pub fn prove() -> Vec<Command> {
    let definitions = bloop_ascii::definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let test = call(NUL_FREE, &V0, &V1);
    p.both_rule(NUL_FREE, &V1, &and(&test, &yes()), &test, &[(1, 8)]);
    let (inverse, domain) = p.with_local_rules(|p| prove_printer_laws(p, s));

    // The parser undoes the printer for what is well-formed: that is the same as
    // that the printer doesn't reject it.
    let well_formed = one(ASCII_WELL_FORMED, &V0);
    let clean = |t: &Term| and(&HOLE, t);
    let read = one(ASCII_PARSE, &one(ASCII_PRINT, &V0));
    let there = p.within(&clean(&read), &domain);
    let back = p.within(&clean(&V0), &domain);
    let back = p.sym(&back);
    let t = p.trans(&there, &inverse);
    let t = p.trans(&t, &back);
    assert_eq!((&*t.l, &*t.r), (&and(&well_formed, &read), &and(&well_formed, &V0)));
    p.qed(&t);

    // Nothing is ignored, and a program is its own canonical form.
    let same = |t: &Term| one(SAME, t);
    let once = p.prove(&same(&V0), &V0, &[(0, 1)]);
    let printed_once = p.inst(&once, &[(0, one(ASCII_PRINT, &V0))]);
    let twice = p.within(&same(&HOLE), &once);
    let back = p.sym(&twice);
    for t in [&printed_once, &back, &twice] {
        let t = p.within(&and(&well_formed, &HOLE), t);
        p.qed(&t);
    }
    let still = p.within(&one(ASCII_WELL_FORMED, &HOLE), &once);
    let still = p.within(&and(&well_formed, &HOLE), &still);
    let is_one = well_formed_is_one(&mut p, &domain);
    let t = p.trans(&still, &is_one);
    p.qed(&t);
    p.finish(count).program
}

/// Proves `and (well_formed x) (well_formed x) = and (well_formed x) 1`: what isn't
/// nothing is a 1. By `domain`, it's the test for a NUL, of which that is known.
fn well_formed_is_one(p: &mut Prover, domain: &Thm) -> Thm {
    let clean = one(NUL_FREE, &one(ASCII_PRINT, &V0));
    let clean_is_one = p.prove(&and(&clean, &clean), &and(&clean, &yes()), &[]);
    let there = p.within(&and(&HOLE, &HOLE), domain);
    let back = p.within(&and(&HOLE, &yes()), domain);
    let back = p.sym(&back);
    let t = p.trans(&there, &clean_is_one);
    p.trans(&t, &back)
}

/// What the proof has to say, as a program without a proof.
pub fn claims() -> Vec<Command> {
    let mut claims = bloop_ascii::definitions();
    let when = |t: Term| and(&one(ASCII_WELL_FORMED, &V0), &t);
    let same = |t: &Term| one(SAME, t);
    let (printed, once) = (one(ASCII_PRINT, &V0), same(&V0));
    let equations = [
        [when(one(ASCII_PARSE, &printed)), when(V0)],
        [when(same(&printed)), when(printed)],
        [when(once.clone()), when(same(&once))],
        [when(same(&once)), when(once.clone())],
        [when(one(ASCII_WELL_FORMED, &once)), when(yes())],
    ];
    claims.extend(equations.map(|[l, r]| Command::Qed(Eqn::Thm(0), l, r)));
    claims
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

/// Proves that the parser undoes the printer unless that rejects its input, and
/// when it does. None of the rules for this are used elsewhere.
fn prove_printer_laws(p: &mut Prover, s: Strings) -> (Thm, Thm) {
    p.split_on(is_too_long);
    let n = numerals::Numerals::new(p, s);
    let short = bounded::keeps_enough(p, &n);
    n.read_digits(p, |t, _| one(NUL_FREE, t));
    numerals::decimal_is_nul_free(p);
    let (undone, start) = printer::parsing_undoes_printing(p, s, &n, short);

    // Say that with the parser itself, whose state is only its own.
    p.rule(undone);
    p.prove_rule(&one(ASCII_PARSE, &V0), &parser::read_from(&V0, &start), &[(0, 1)]);
    let text = one(ASCII_PRINT, &V0);
    let clean = one(NUL_FREE, &text);
    let [l, r] = [and(&clean, &one(ASCII_PARSE, &text)), and(&clean, &V0)];
    let inverse = p.prove(&l, &r, &[]);

    // The same for the grammar, which starts with a command on its stack.
    let start = lit(&Cmd.code(), &E);
    p.prove_rule(&one(ASCII_WELL_FORMED, &V0), &call(WELL_FORMED_FROM, &V0, &start), &[(0, 1)]);
    let domain = printer::domain(p);
    (inverse, domain)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_nul_test_is_right() {
        let mut p = Prover::new(bloop_ascii::definitions());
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
