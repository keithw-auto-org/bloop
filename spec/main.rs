//! What Bloop is, and why a proof in it can be believed. See README.md.
//!
//! `language.rs` is what has to be read. This file has the results.

mod language;
mod rules;
mod soundness;
mod unambiguous;

use language::*;
use rules::*;
use vstd::prelude::*;

verus! {

/// If some bits are the encoding of a program that follows the rules, then
/// they encode no other program, and every equation that it states is true.
proof fn proofs_can_be_believed(bits: Bits, program: Program, end: State)
    requires bits == encode(program), accepted(program, end),
    ensures
        forall|other: Program| #[trigger] encode(other) == bits ==> other == program,
        forall|l: Term, r: Term| #[trigger] states(program, l, r)
            ==> is_true(end.functions, l, r),
{
    assert forall|other: Program| #[trigger] encode(other) == bits implies other == program by {
        unambiguous::unambiguous(other, program);
    }
    soundness::sound(program, end);
}

/// So no program that follows the rules states `e = 0`.
proof fn consistent(program: Program, end: State)
    requires accepted(program, end),
    ensures !states(program, Term::E, Term::Bit(false, Box::new(Term::E))),
{
    let zero = Term::Bit(false, Box::new(Term::E));
    if states(program, Term::E, zero) {
        soundness::sound(program, end);
        let vars: Values = |n: u32| seq![];
        assert(value(end.functions, Term::E, vars) == value(end.functions, zero, vars));
        assert(value(end.functions, zero, vars).len() == 1);
    }
}

/// The rules do accept something. This program defines a function that always
/// gives e, and proves that by induction.
proof fn an_example()
    ensures
        ({
            let e = Term::E;
            let call = Term::Call(0, Box::new(Term::Var(0)), Box::new(Term::Var(1)));
            let program = seq![
                Command::Define(e, e, e),
                Command::Induct(0, Term::Var(1), e, Fact::Term(e), Fact::Term(e), Fact::Term(e)),
                Command::Qed(Eqn::Thm(0), call, e),
            ];
            states(program, call, e) && exists|end: State| accepted(program, end)
        }),
{
    let e = Term::E;
    let call = Term::Call(0, Box::new(Term::Var(0)), Box::new(Term::Var(1)));
    let define = Command::Define(e, e, e);
    let induct = Command::Induct(0, Term::Var(1), e, Fact::Term(e), Fact::Term(e), Fact::Term(e));
    let qed = Command::Qed(Eqn::Thm(0), call, e);
    let program = seq![define, induct, qed];

    let start = State { functions: seq![], theorems: seq![] };
    let defined = State { functions: seq![Definition { base: e, step0: e, step1: e }], ..start };
    let proved = State { theorems: seq![Equation { l: call, r: e }], ..defined };
    assert(start.functions.push(Definition { base: e, step0: e, step1: e }) =~= defined.functions);
    assert(defined.theorems.push(Equation { l: call, r: e }) =~= proved.theorems);
    assert(allowed(start, define, defined));
    assert(allowed(defined, induct, proved));
    assert(allowed(proved, qed, proved));

    let last = program.drop_first().drop_first();
    assert(last.drop_first() =~= seq![]);
    assert(last[0] == qed && program.drop_first()[0] == induct);
    assert(runs(proved, last.drop_first(), proved));
    assert(runs(proved, last, proved));
    assert(runs(defined, program.drop_first(), proved));
    assert(accepted(program, proved));
    assert(program[2] == qed);
}

fn main() {}

} // verus!
