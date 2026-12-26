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
//! So to know what `bloop-ascii claims` and `verify` take a program to claim,
//! it's enough to read `filter.rs`, and the printer.

mod filter;
mod steps;

use crate::canonical::is_too_long;
use crate::canonical::numerals::{self, Numerals};
use crate::strings::{Strings, app};
use bloop::{Command, Eqn, Term};
use bloop_ascii::functions::{AND, MEANING, MEANING_FROM, NUL_FREE, PRINT, RUN};
use bloop_ascii::symbols::Sym;
use bloop_prove::*;

/// The functions that the theorem is about: the printer, the parser, `MEANING`,
/// and the rule for text. Also the numbers of the last one's two functions.
fn definitions() -> (Vec<Command>, [u32; 2]) {
    let mut definitions = bloop_ascii::meaning_definitions();
    let filter = filter::append_to(&mut definitions);
    (definitions, filter)
}

/// What a certificate has to prove.
pub fn claims() -> Vec<Command> {
    let (mut claims, [_, filter]) = definitions();
    claims.extend(
        [rule_statement(filter), joining_statement()].map(|[l, r]| Command::Qed(Eqn::Thm(0), l, r)),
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

/// What a program claims is followed by what the commands after it claim.
fn joining_statement() -> [Term; 2] {
    let meaning = |x: &Term| one(MEANING, x);
    if_well_formed([meaning(&app(&V0, &V1)), app(&meaning(&V0), &meaning(&V1))])
}

/// The proof.
pub fn prove() -> Vec<Command> {
    let (definitions, [filter, whole]) = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    p.split_on(is_too_long);
    let n = Numerals::new(&mut p, s);
    n.read_digits(&mut p, |t, _| one(NUL_FREE, t));
    numerals::decimal_is_nul_free(&mut p);
    let t = p.with_local_rules(|p| steps::prove(p, s, &n, filter));

    // Say that with the functions themselves, which start at the start.
    let cmd = lit(&Sym::Cmd.code(), &E);
    p.prove_rule(&one(PRINT, &V0), &call(RUN, &V0, &cmd), &[(0, 1)]);
    let start = lit("00", &cmd);
    p.prove_rule(&one(MEANING, &V0), &call(MEANING_FROM, &V0, &start), &[(0, 1)]);
    let start = lit(&filter::between(filter::At::Start), &E);
    p.prove_rule(&one(whole, &V0), &call(filter, &V0, &start), &[(0, 1)]);
    state(&mut p, &t, rule_statement(whole));
    let t = p.with_local_rules(|p| steps::joining(p, s));
    state(&mut p, &t, joining_statement());
    p.finish(count).program
}

/// Adds a statement that is `t`, once both sides are simplified.
fn state(p: &mut Prover, t: &Thm, [l, r]: [Term; 2]) {
    let (l, r) = (p.simp(&l), p.simp(&r));
    let t = p.trans(&l, t);
    let back = p.sym(&r);
    let t = p.trans(&t, &back);
    p.qed(&t);
}
