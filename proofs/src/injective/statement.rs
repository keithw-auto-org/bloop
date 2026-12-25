//! The certificate policy. This module builds terms directly and does
//! not depend on the proof generator or its simplifier.

use bloop::{Command, Result, Tail, Term};
use bloop_ascii::functions::{AND, APPEND, DROP, EQUAL, NONEMPTY, NOT, PRINT};
use bloop_ascii::{PRINTER, parse};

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

/// What every certificate starts with.
pub(super) fn definitions() -> Vec<Command> {
    let printer = parse(PRINTER).expect("the printer is canonical");
    printer.into_iter().chain(nul_test()).collect()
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
