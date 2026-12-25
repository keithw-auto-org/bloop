//! Two theorems about the canonical ASCII printer, for all bitstrings x and y
//! whose text has no NUL byte.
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

use crate::strings::{Strings, and, app, not, yes};
use bloop::{Command, Result, Tail, Term};
use bloop_ascii::functions::{AND, DROP, EQUAL, NONEMPTY, PRINT};
use bloop_ascii::{PRINTER, parse};
use bloop_prove::*;

/// `any1 x e` is whether x has a 1.
const ANY1: u32 = PRINT + 1;

/// `nul_free t e` is whether the text t has no NUL. It reads t a bit at a time,
/// and its second argument is the bits read so far of the current byte. If
/// the byte is complete with this bit, it must have a 1.
const NUL_FREE: u32 = PRINT + 2;

/// The definitions of these, which the statements need besides the printer's.
fn nul_test() -> [Command; 2] {
    let rest = |byte: &Term| call(NUL_FREE, &V0, byte);
    // The byte has seven bits before this one.
    let last = one(NONEMPTY, &call(DROP, &lit("111111", &E), &V1));
    let step = |b: &str, after_last: Term| {
        let more = and(&not(&last), &rest(&lit(b, &V1)));
        app(&and(&last, &after_last), &more)
    };
    let has_1 = and(&one(ANY1, &V1), &rest(&E));
    [
        Command::Define([E, one(ANY1, &V0), yes()]),
        Command::Define([yes(), step("0", has_1), step("1", rest(&E))]),
    ]
}

/// `print x`, and whether it has no NUL.
fn printed(x: &Term) -> [Term; 2] {
    let text = one(PRINT, x);
    [text.clone(), one(NUL_FREE, &text)]
}

/// What it means that the function `read` undoes printing.
fn inverse_statement(read: u32) -> [Term; 2] {
    let [text, nul_free] = printed(&V0);
    [and(&nul_free, &one(read, &text)), and(&nul_free, &V0)]
}

/// What it means that the printer is injective.
fn injective_statement() -> [Term; 2] {
    let ([x, nul_free], [y, _]) = (printed(&V0), printed(&V1));
    [and(&nul_free, &call(EQUAL, &x, &y)), and(&nul_free, &call(EQUAL, &V0, &V1))]
}

/// What every certificate starts with.
fn definitions() -> Vec<Command> {
    let printer = parse(PRINTER).expect("the printer is canonical");
    printer.into_iter().chain(nul_test()).collect()
}

/// The proof: the printer, the NUL test, and the proofs of both theorems, each
/// ending in a `qed`.
pub fn prove() -> Vec<Command> {
    let definitions = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    let n = numerals::Numerals::new(&mut p, s);
    numerals::nul_free_rules(&mut p, &n);
    let parser = parser::Parser::new(&mut p, n.value);
    let (undone, text, start) = printer::parsing_undoes_printing(&mut p, s, &n, &parser);

    // Say that with the printer itself, and with a function of the text alone.
    p.rule(undone);
    let read = p.define(|_| [E, lit("0", &V0), lit("1", &V0)].map(|t| parser.parse(&t, &start)));
    p.prove_rule(&one(read, &V0), &parser.parse(&V0, &start), &[(0, 1)]);
    let [l, r] = inverse_statement(read);
    let t = p.prove(&l, &r, &[]);
    p.qed(&t);

    let t = injective(&mut p, &parser, &text, &start);
    p.qed(&t);
    p.finish(count).program
}

/// Checks a certificate, as packed bytes. It must be about the printer in the
/// `bloop_ascii` crate, state both theorems, and be accepted by the checker.
pub fn check(certificate: &[u8]) -> Result<()> {
    check_program(bloop::decode(&bloop::unpad(certificate)?)?)
}

/// Check the same certificate in the ASCII syntax used by `export`.
pub fn check_text(text: &str) -> Result<()> {
    check_program(parse(text)?)
}

/// Check the statements and the proof on the very same commands.
fn check_program(program: Vec<Command>) -> Result<()> {
    check_statements(&program)?;
    bloop::check_commands(program)
}

fn check_statements(program: &[Command]) -> Result<()> {
    if !program.starts_with(&definitions()) {
        return Err("it doesn't start with this printer and NUL test".into());
    }
    let stated: Vec<[&Term; 2]> = program
        .iter()
        .filter_map(|cmd| match cmd {
            Command::Qed(_, l, r) => Some([l, r]),
            _ => None,
        })
        .collect();
    let [inverse, injective] = &stated[..] else {
        return Err(format!("it states {} theorems instead of 2", stated.len()));
    };
    // `read` can be any function that makes the statement true.
    let read = |l: &Term| match &l.tail {
        Tail::Call(AND, _, read) => match read.tail {
            Tail::Call(f, ..) => Some(f),
            _ => None,
        },
        _ => None,
    };
    if !read(inverse[0]).is_some_and(|f| *inverse == inverse_statement(f).each_ref()) {
        return Err("its first theorem isn't that printing has an inverse".into());
    }
    if *injective != injective_statement().each_ref() {
        return Err("its second theorem isn't that the printer is injective".into());
    }
    Ok(())
}

/// From the fact that parsing undoes printing, the printer is injective.
fn injective(
    p: &mut Prover,
    parser: &parser::Parser,
    text: &Term,
    start: &Term,
) -> Thm {
    let equal = |a: &Term, b: &Term| call(EQUAL, a, b);
    let same = equal(&V0, &V1);
    let replace = p.replace();

    let texts = [V0, V1].map(|v| subst(text, &[(0, v)]));
    let nul_free = one(NUL_FREE, &texts[0]);
    let same_text = equal(&texts[0], &texts[1]);
    let replace_text = p.inst(&replace, &[(0, texts[0].clone()), (1, texts[1].clone())]);

    // If the texts are the same, without a NUL, then so are the programs:
    // both sides of `replace_text`, parsed.
    let parsed = and(&one(NUL_FREE, &HOLE), &parser.parse(&HOLE, start));
    let t = given(p, &replace_text, &parsed, &[]);
    let no_nul = given(p, &replace_text, &one(NUL_FREE, &HOLE), &[]);
    let no_nul = p.sym(&no_nul);
    let no_nul = p.within(&and(&HOLE, &V1), &no_nul);
    let no_nul = p.simplify(&no_nul);
    let t = p.trans(&t, &no_nul);
    let condition = and(&same_text, &nul_free);
    let [l, r] = [V0, V1].map(|v| p.simp(&and(&condition, &v)));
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
    let [l, r] = injective_statement().map(|side| p.simp(&side));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    p.trans(&t, &r)
}

/// From `and g u = and g w`, `and g c(u) = and g c(w)`, where `c` marks
/// the places with `HOLE`. It may use v2, which then gets a value in `s`.
fn given(p: &mut Prover, t: &Thm, c: &Term, s: &[(u32, Term)]) -> Thm {
    let at = |z: &Term| subst(c, &[(9, z.clone())]);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_nul_test_is_right() {
        let mut p = Prover::new(definitions());
        let characters = (0..128).map(|c| char::from(c).to_string());
        // The second of these has 13 zeros in a row, but in two bytes.
        let texts = ["", "\u{1}@", "define e e e\n", "define\0", "\0define", "a\0b", "\u{1}\0@"];
        for text in characters.chain(texts.map(String::from)) {
            let t = p.simp(&one(NUL_FREE, &lit(&parser::ascii(&text), &E)));
            let expected = if text.contains('\0') { E } else { yes() };
            assert_eq!(*t.r, expected, "{text:?}");
        }
    }
}
