//! The certificate policy. This module builds terms directly and does
//! not depend on the proof generator or its simplifier.

use super::grammar;
use bloop::{Command, Result, Term};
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
    let mut prefix = bloop_ascii::definitions();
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

/// Checks a certificate, as packed bytes. It must be about the printer in the
/// `bloop_ascii` crate, state all five theorems, and be accepted by the checker.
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
    let (prefix, accept) = definitions();
    if !program.starts_with(&prefix) {
        return Err("it doesn't start with this printer, parser and grammar".into());
    }
    let stated: Vec<[&Term; 2]> = program
        .iter()
        .filter_map(|cmd| match cmd {
            Command::Qed(_, l, r) => Some([l, r]),
            _ => None,
        })
        .collect();
    let [complete, sound, injective, domain, joining] = &stated[..] else {
        return Err(format!("it states {} theorems instead of 5", stated.len()));
    };
    if *complete != complete_statement().each_ref() {
        return Err("wrong statement that the parser is complete".into());
    }
    if *sound != sound_statement().each_ref() {
        return Err("wrong statement that the parser is sound".into());
    }
    if *injective != injective_statement().each_ref() {
        return Err("wrong statement that the printer is injective".into());
    }
    if *domain != domain_statement(accept).each_ref() {
        return Err("wrong printer domain statement".into());
    }
    if *joining != joining_statement().each_ref() {
        return Err("wrong joining statement".into());
    }
    Ok(())
}
