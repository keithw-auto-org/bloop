//! The certificate policy. This module builds terms directly and does
//! not depend on the proof generator or its simplifier.

use super::grammar;
use bloop::{Command, Eqn, Result, Term};
use bloop_ascii::functions::{AND, APPEND, EQUAL, NUL_FREE, PARSE, PRINT, TAIL};
use bloop_ascii::parse;

const E: Term = Term::e();
const V0: Term = Term::var(0);
const V1: Term = Term::var(1);

fn call(f: u32, x: &Term, y: &Term) -> Term {
    Term::call(f, x.clone(), y.clone())
}

fn one(f: u32, x: &Term) -> Term {
    call(f, x, &E)
}

fn and(x: &Term, y: &Term) -> Term {
    call(AND, x, y)
}

/// `print x`, and whether it has no NUL.
fn printed(x: &Term) -> [Term; 2] {
    let text = one(PRINT, x);
    [text.clone(), one(NUL_FREE, &text)]
}

/// What it means that `parse` accepts all that the printer prints: for a text
/// without NUL, it gives a 1 and then the program.
pub(super) fn complete_statement() -> [Term; 2] {
    let [text, clean] = printed(&V0);
    [one(PARSE, &text), and(&clean, &V0.after([true]))]
}

/// What it means that all that `parse` accepts is right: if it gives a bit and
/// then x, for any text, then the printer prints x as that text.
pub(super) fn sound_statement() -> [Term; 2] {
    let parsed = one(PARSE, &V0);
    [and(&parsed, &one(PRINT, &one(TAIL, &parsed))), and(&parsed, &V0)]
}

/// What it means that the printer is injective.
pub(super) fn injective_statement() -> [Term; 2] {
    let ([x, nul_free], [y, _]) = (printed(&V0), printed(&V1));
    [and(&nul_free, &call(EQUAL, &x, &y)), and(&nul_free, &call(EQUAL, &V0, &V1))]
}

/// What every certificate starts with: the printer, the parser, and the binary
/// grammar.
pub(super) fn definitions() -> (Vec<Command>, u32) {
    let mut prefix = bloop_ascii::parser_definitions();
    let accept = grammar::append_to(&mut prefix);
    (prefix, accept)
}

/// The domain is exactly the independently specified binary grammar.
pub(super) fn domain_statement(accept: u32) -> [Term; 2] {
    [call(accept, &V0, &grammar::start()), printed(&V0)[1].clone()]
}

/// A program's text is followed by that of whatever comes after the program.
/// So a program can be printed one command at a time.
pub(super) fn joining_statement() -> [Term; 2] {
    let ([x, clean], [y, _]) = (printed(&V0), printed(&V1));
    let joined = one(PRINT, &call(APPEND, &V0, &V1));
    [and(&clean, &joined), and(&clean, &call(APPEND, &x, &y))]
}

/// What a certificate has to prove: the definitions, and the five theorems.
pub fn claims() -> Vec<Command> {
    let (mut claims, accept) = definitions();
    let theorems = [
        complete_statement(),
        sound_statement(),
        injective_statement(),
        domain_statement(accept),
        joining_statement(),
    ];
    // Which theorem has each statement is up to the certificate.
    claims.extend(theorems.map(|[l, r]| Command::Qed(Eqn::Thm(0), l, r)));
    claims
}

/// Checks a certificate, as packed bytes. It must be about the printer and
/// parser in the `bloop_ascii` crate, and prove the five theorems.
pub fn check(certificate: &[u8]) -> Result<()> {
    bloop::check_claims(&claims(), bloop::decode(&bloop::unpad(certificate)?)?)
}

/// Check the same certificate in the ASCII syntax used by `export`.
pub fn check_text(text: &str) -> Result<()> {
    bloop::check_claims(&claims(), parse(text)?)
}
