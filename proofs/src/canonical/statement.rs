//! The certificate policy. This module builds terms directly and does
//! not depend on the proof generator or its simplifier.

use super::grammar;
use bloop::{Command, Result, Tail, Term};
use bloop_ascii::functions::{AND, APPEND, DROP, EQUAL, NONEMPTY, NOT, PRINT};
use bloop_ascii::{parse, printer_definitions};

const E: Term = Term::e();
const V0: Term = Term::var(0);
const V1: Term = Term::var(1);

fn call(f: u32, x: &Term, y: &Term) -> Term {
    Term::call(f, x.clone(), y.clone())
}

fn one(f: u32, x: &Term) -> Term {
    call(f, x, &E)
}

fn yes() -> Term {
    Term::literal(vec![true])
}

fn and(x: &Term, y: &Term) -> Term {
    call(AND, x, y)
}

/// `any1 x e` is whether x has a 1.
const ANY1: u32 = PRINT + 1;

/// `nul_free t e` is whether the text t has no NUL. It reads t a bit at a time,
/// and its second argument is the bits read so far of the current byte. If
/// the byte is complete with this bit, it must have a 1.
pub(super) const NUL_FREE: u32 = PRINT + 2;

/// The definitions of these, which the statements need besides the printer's.
fn nul_test() -> [Command; 2] {
    let rest = |byte: &Term| call(NUL_FREE, &V0, byte);
    // The byte has seven bits before this one.
    let last = one(NONEMPTY, &call(DROP, &Term::literal(vec![true; 6]), &V1));
    let step = |b: bool, after_last: Term| {
        let more = and(&one(NOT, &last), &rest(&V1.after([b])));
        call(APPEND, &and(&last, &after_last), &more)
    };
    let has_1 = and(&one(ANY1, &V1), &rest(&E));
    [
        Command::Define([E, one(ANY1, &V0), yes()]),
        Command::Define([yes(), step(false, has_1), step(true, rest(&E))]),
    ]
}

/// `print x`, and whether it has no NUL.
fn printed(x: &Term) -> [Term; 2] {
    let text = one(PRINT, x);
    [text.clone(), one(NUL_FREE, &text)]
}

/// What it means that the function `read` undoes printing.
pub(super) fn inverse_statement(read: u32) -> [Term; 2] {
    let [text, nul_free] = printed(&V0);
    [and(&nul_free, &one(read, &text)), and(&nul_free, &V0)]
}

/// What it means that the printer is injective.
pub(super) fn injective_statement() -> [Term; 2] {
    let ([x, nul_free], [y, _]) = (printed(&V0), printed(&V1));
    [and(&nul_free, &call(EQUAL, &x, &y)), and(&nul_free, &call(EQUAL, &V0, &V1))]
}

/// Recognize canonical text by checking the candidate's spelling.
/// A reader is free to return an arbitrary candidate on other texts.
pub(super) fn canonical(read: u32, t: &Term) -> Term {
    let spelled = one(PRINT, &one(read, t));
    and(&one(NUL_FREE, t), &call(EQUAL, &spelled, t))
}

pub(super) fn recognizer(read: u32) -> [Term; 3] {
    [E, V0.after([false]), V0.after([true])].map(|t| canonical(read, &t))
}

/// Recognizing a printed program is exactly the NUL test.
pub(super) fn complete_statement(recognize: u32) -> [Term; 2] {
    let [text, clean] = printed(&V0);
    [one(recognize, &text), clean]
}

/// Printing after reading is the identity on recognized text.
pub(super) fn sound_statement(read: u32, recognize: u32) -> [Term; 2] {
    let valid = one(recognize, &V0);
    [and(&valid, &one(PRINT, &one(read, &V0))), and(&valid, &V0)]
}

/// What every certificate starts with.
pub(super) fn definitions() -> (Vec<Command>, u32) {
    let mut prefix = printer_definitions();
    prefix.extend(nul_test());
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
/// `bloop_ascii` crate, state all six theorems, and be accepted by the checker.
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
        return Err("it doesn't start with this printer, NUL test and grammar".into());
    }
    let stated: Vec<[&Term; 2]> = program
        .iter()
        .filter_map(|cmd| match cmd {
            Command::Qed(_, l, r) => Some([l, r]),
            _ => None,
        })
        .collect();
    let [inverse, injective, complete, sound, domain, joining] = &stated[..] else {
        return Err(format!("it states {} theorems instead of 6", stated.len()));
    };
    // `read` can be any function that makes the statement true.
    let read = |l: &Term| match &l.tail {
        Tail::Call(AND, _, read) => match read.tail {
            Tail::Call(f, ..) => Some(f),
            _ => None,
        },
        _ => None,
    };
    let reader = read(inverse[0]).ok_or("missing reader in first theorem")?;
    if *inverse != inverse_statement(reader).each_ref() {
        return Err("its first theorem isn't that printing has an inverse".into());
    }
    if *injective != injective_statement().each_ref() {
        return Err("its second theorem isn't that the printer is injective".into());
    }
    // Pin the recognizer's definition as well as its two uses. Otherwise
    // a certificate could pick its own notion of canonical text.
    let Tail::Call(recognize, ..) = complete[0].tail else {
        return Err("missing recognizer in third theorem".into());
    };
    let definition = program.iter().filter_map(|cmd| match cmd {
        Command::Define(bodies) => Some(bodies),
        _ => None,
    }).nth(recognize as usize);
    if definition != Some(&recognizer(reader)) {
        return Err("wrong canonical text recognizer".into());
    }
    if *complete != complete_statement(recognize).each_ref() {
        return Err("wrong completeness statement".into());
    }
    if *sound != sound_statement(reader, recognize).each_ref() {
        return Err("wrong soundness statement".into());
    }
    if *domain != domain_statement(accept).each_ref() {
        return Err("wrong printer domain statement".into());
    }
    if *joining != joining_statement().each_ref() {
        return Err("wrong joining statement".into());
    }
    Ok(())
}
