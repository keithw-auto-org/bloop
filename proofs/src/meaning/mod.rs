//! What a program claims, by a rule for its text that is easy to read, and a
//! proof that `MEANING` gives the same.
//!
//! `filter.rs` has the rule: `define` lines stay, `qed` lines cite t0 instead,
//! and the rest go. The theorem says that this is what `MEANING` does, for the
//! text of any program:
//!
//! ```text
//! and (nul_free (print x)) (print (meaning x))
//!     = and (nul_free (print x)) (filter (print x))
//! ```
//!
//! It also says that this can be done one command at a time:
//!
//! ```text
//! and (nul_free (print x)) (meaning (append x y))
//!     = and (nul_free (print x)) (append (meaning x) (meaning y))
//! ```
//!
//! And the same for the program that a text is parsed as, with `parse x` as the
//! condition, since a source is read a line at a time.
//!
//! So to know what `bloop-ascii claims` and `verify` take a program to claim,
//! it's enough to read `filter.rs`, and the printer.

mod filter;
mod steps;

use crate::text::is_too_long;
use crate::text::numerals::{self, Numerals};
use crate::inverse::given;
use crate::strings::{Strings, and, app};
use bloop::{Command, Eqn, Term};
use bloop_ascii::functions::{
    AND, EQUAL, MEANING, MEANING_FROM, NUL_FREE, PARSE, PRINT, READ, RUN, TAIL,
};
use bloop_ascii::symbols::Sym;
use bloop_prove::*;

/// The functions that the theorem is about: the printer, the parser, `MEANING`,
/// and the rule for text. Also the numbers of the last one's two functions.
fn all_definitions() -> (Vec<Command>, [u32; 2]) {
    let mut definitions = bloop_ascii::meaning_definitions();
    let filter = filter::append_to(&mut definitions);
    (definitions, filter)
}

/// The same definitions, and the number of the rule for text.
pub(crate) fn definitions() -> (Vec<Command>, u32) {
    let (definitions, [_, whole]) = all_definitions();
    (definitions, whole)
}

/// What the proof about meaning has to prove.
pub fn claims() -> Vec<Command> {
    let (mut claims, [_, filter]) = all_definitions();
    claims.extend(
        [rule_statement(filter), clean_statement(), joining_statement(), source_joining_statement()]
            .map(|[l, r]| Command::Qed(Eqn::Thm(0), l, r)),
    );
    claims
}

/// Two terms, given that the text of the program v0 has no NUL.
fn if_well_formed(sides: [Term; 2]) -> [Term; 2] {
    let clean = one(NUL_FREE, &one(PRINT, &V0));
    sides.map(|t| Term::call(AND, clean.clone(), t))
}

/// `MEANING` does to a program what the rule does to its text.
fn rule_statement(filter: u32) -> [Term; 2] {
    if_well_formed([one(PRINT, &one(MEANING, &V0)), one(filter, &one(PRINT, &V0))])
}

/// What a well-formed program claims is a well-formed program: if the text of one
/// has no NUL, neither does that of the other.
fn clean_statement() -> [Term; 2] {
    let clean = |x: &Term| one(NUL_FREE, &one(PRINT, x));
    let [l, _] = if_well_formed([clean(&one(MEANING, &V0)), E]);
    [l, clean(&V0)]
}

/// What a program claims is followed by what the commands after it claim.
fn joining_statement() -> [Term; 2] {
    let meaning = |x: &Term| one(MEANING, x);
    if_well_formed([meaning(&app(&V0, &V1)), app(&meaning(&V0), &meaning(&V1))])
}

/// The proof.
pub fn prove() -> Vec<Command> {
    let (definitions, [filter, whole]) = all_definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    p.split_on(is_too_long);
    let n = Numerals::new(&mut p, s);
    n.read_digits(&mut p, |t, _| one(NUL_FREE, t));
    numerals::decimal_is_nul_free(&mut p);
    let (t, clean) = p.with_local_rules(|p| steps::prove(p, s, &n, filter));

    // Say that with the functions themselves, which start at the start.
    let cmd = lit(&Sym::Cmd.code(), &E);
    p.prove_rule(&one(PRINT, &V0), &call(RUN, &V0, &cmd), &[(0, 1)]);
    let start = lit("00", &cmd);
    p.prove_rule(&one(MEANING, &V0), &call(MEANING_FROM, &V0, &start), &[(0, 1)]);
    let start = lit(&filter::between(filter::At::Start), &E);
    p.prove_rule(&one(whole, &V0), &call(filter, &V0, &start), &[(0, 1)]);
    state(&mut p, &t, rule_statement(whole));
    state(&mut p, &clean, clean_statement());
    let t = p.with_local_rules(|p| steps::joining(p, s));
    state(&mut p, &t, joining_statement());
    prove_source_joining(&mut p, &t);
    p.finish(count).program
}

/// The same for the program that a text is parsed as. This is how a source is
/// read a line at a time: `joins` in `bloop/src/layer.rs` supposes this.
fn source_joining_statement() -> [Term; 2] {
    let (parsed, meaning) = (one(PARSE, &V0), |x: &Term| one(MEANING, x));
    let program = one(TAIL, &parsed);
    [meaning(&app(&program, &V1)), app(&meaning(&program), &meaning(&V1))]
        .map(|t| Term::call(AND, parsed.clone(), t))
}

/// Proves that, from the same for a program whose text has no NUL.
fn prove_source_joining(p: &mut Prover, joining: &Thm) {
    let nul_free = |t: &Term| one(NUL_FREE, t);
    let read = one(READ, &V0);
    let (printed, meaning) = (one(PRINT, &read), |x: &Term| one(MEANING, x));
    let same = call(EQUAL, &printed, &V0);
    let parsed = and(&and(&nul_free(&V0), &same), &read.after([true]));
    p.prove_rule(&one(PARSE, &V0), &parsed, &[(0, 1)]);

    // Printing the program gives the text, so that has no NUL.
    let [v2, v3] = [2, 3].map(Term::var);
    let replaced = p.replace();
    let replaced = p.inst(&replaced, &[(0, printed), (1, V0)]);
    let clean = given(p, &replaced, &and(&nul_free(&HOLE), &v2), &[]);
    let read = one(READ, &V0);
    let joining = p.inst(joining, &[(0, read.clone())]);
    let joining = p.within(&and(&same, &HOLE), &joining);
    let joining = p.simplify(&joining);
    let [l, r] = [meaning(&app(&read, &V1)), app(&meaning(&read), &meaning(&V1))];
    let [there, back] = [l.clone(), r.clone()].map(|t| {
        let t = p.inst(&clean, &[(2, t)]);
        p.simplify(&t)
    });
    let there = p.sym(&there);
    let t = p.trans(&there, &joining);
    let t = p.trans(&t, &back);
    // Say that with the conditions in the order that the statement has, where
    // they are also part of the program.
    let program = and(&V0, &and(&V1, &v2));
    let when = |t: &Term| and(&V0, &and(&V1, t));
    let turned = |t: &Term| and(&V0, &and(&V1, &and(&V0, t)));
    let with = [(0, nul_free(&V0)), (1, same), (2, read), (3, V1)];
    let sides = [
        [meaning(&app(&program, &v3)), meaning(&app(&v2, &v3))],
        [app(&meaning(&program), &meaning(&v3)), app(&meaning(&v2), &meaning(&v3))],
    ];
    let [l, r] = sides.map(|[from, to]| {
        let t = p.prove(&when(&from), &turned(&to), &[(0, 1), (1, 1)]);
        let t = p.inst(&t, &with);
        p.simplify(&t)
    });
    let t = p.within(&and(&nul_free(&V0), &HOLE), &t);
    let t = p.simplify(&t);
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    let t = p.trans(&t, &r);
    state(p, &t, source_joining_statement());
}

/// Adds a statement that is `t`, once both sides are simplified.
fn state(p: &mut Prover, t: &Thm, [l, r]: [Term; 2]) {
    let (l, r) = (p.simp(&l), p.simp(&r));
    let t = p.trans(&l, t);
    let back = p.sym(&r);
    let t = p.trans(&t, &back);
    p.qed(&t);
}
