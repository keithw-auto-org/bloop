//! The rules: what each command may add to what is known.
//!
//! Nobody has to read these to believe a proof, because `soundness.rs` shows
//! that they only ever add what is true. They are for whoever writes a checker.

use crate::language::*;
use vstd::prelude::*;

verus! {

pub struct Equation { pub l: Term, pub r: Term }

/// What is known so far: some functions, and theorems about them.
pub struct State {
    pub functions: Functions,
    pub theorems: Seq<Equation>,
}

// ----------------------------------------------------------- Valid terms

/// Whether a term only calls the first `count` functions.
pub open spec fn valid_term(t: Term, count: nat) -> bool
    decreases t,
{
    match t {
        Term::E | Term::Var(_) => true,
        Term::Bit(_, rest) => valid_term(*rest, count),
        Term::Call(f, a, b) =>
            (f as nat) < count && valid_term(*a, count) && valid_term(*b, count),
    }
}

/// Whether a term can be in the definition of fN. It may have v1, and call
/// functions before fN. If it's a step, it may also have v0, and call fN, but
/// only with v0 as the first argument.
pub open spec fn valid_body(t: Term, n: nat, step: bool) -> bool
    decreases t,
{
    match t {
        Term::E => true,
        Term::Bit(_, rest) => valid_body(*rest, n, step),
        Term::Var(x) => x == 1 || (step && x == 0),
        Term::Call(f, a, b) =>
            ((f as nat) < n || (step && f as nat == n && *a == Term::Var(0)))
                && valid_body(*a, n, step) && valid_body(*b, n, step),
    }
}

pub open spec fn valid_definition(d: Definition, n: nat) -> bool {
    valid_body(d.base, n, false) && valid_body(d.step0, n, true) && valid_body(d.step1, n, true)
}

// ---------------------------------------------- Substitution and matching

/// Terms for some variables.
pub type Bindings = Map<u32, Term>;

/// Puts terms in place of the variables that are bound, all at once.
pub open spec fn subst(t: Term, bindings: Bindings) -> Term
    decreases t,
{
    match t {
        Term::E => t,
        Term::Bit(b, rest) => Term::Bit(b, Box::new(subst(*rest, bindings))),
        Term::Var(n) => if bindings.dom().contains(n) { bindings[n] } else { t },
        Term::Call(f, a, b) =>
            Term::Call(f, Box::new(subst(*a, bindings)), Box::new(subst(*b, bindings))),
    }
}

/// Adds to the bindings what makes `pattern` the same as `t`, if anything does.
pub open spec fn matching(pattern: Term, t: Term, bindings: Bindings) -> Option<Bindings>
    decreases pattern,
{
    match (pattern, t) {
        (Term::Var(n), _) => if !bindings.dom().contains(n) {
            Some(bindings.insert(n, t))
        } else if bindings[n] == t {
            Some(bindings)
        } else {
            None
        },
        (Term::E, Term::E) => Some(bindings),
        (Term::Bit(b, p), Term::Bit(c, u)) =>
            if b == c { matching(*p, *u, bindings) } else { None },
        (Term::Call(f, p, q), Term::Call(g, u, v)) => if f == g {
            match matching(*p, *u, bindings) {
                Some(more) => matching(*q, *v, more),
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// What an equation turns `t` into: from left to right if its left side
/// matches, and otherwise from right to left, if its right side does.
pub open spec fn apply(eqn: Equation, t: Term) -> Option<Term> {
    match matching(eqn.l, t, Map::empty()) {
        Some(bindings) => Some(subst(eqn.r, bindings)),
        None => match matching(eqn.r, t, Map::empty()) {
            Some(bindings) => Some(subst(eqn.l, bindings)),
            None => None,
        },
    }
}

// ------------------------------------------------------------------ Paths

/// The part of a term at a path, if there is one.
pub open spec fn part(t: Term, path: Seq<Step>) -> Option<Term>
    decreases path.len(),
{
    if path.len() == 0 {
        Some(t)
    } else {
        match (path[0], t) {
            (Step::S, Term::Bit(_, rest)) => part(*rest, path.drop_first()),
            (Step::A, Term::Call(_, a, _)) => part(*a, path.drop_first()),
            (Step::B, Term::Call(_, _, b)) => part(*b, path.drop_first()),
            _ => None,
        }
    }
}

/// The term with `new` at a path where it has a part.
pub open spec fn replace(t: Term, path: Seq<Step>, new: Term) -> Term
    decreases path.len(),
{
    if path.len() == 0 {
        new
    } else {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(b, u)) => Term::Bit(b, Box::new(replace(*u, rest, new))),
            (Step::A, Term::Call(f, a, b)) => Term::Call(f, Box::new(replace(*a, rest, new)), b),
            (Step::B, Term::Call(f, a, b)) => Term::Call(f, a, Box::new(replace(*b, rest, new))),
            _ => t,
        }
    }
}

// ---------------------------------------------------------- Normal forms

/// What a call becomes by its function's definition, if its first argument is
/// e or starts with a bit.
pub open spec fn unfold(fs: Functions, t: Term) -> Option<Term> {
    match t {
        Term::Call(f, a, b) if (f as int) < fs.len() => {
            let d = fs[f as int];
            match *a {
                Term::E => Some(subst(d.base, map![1u32 => *b])),
                Term::Bit(bit, rest) =>
                    Some(subst(
                        if bit { d.step1 } else { d.step0 },
                        map![0u32 => *rest, 1u32 => *b],
                    )),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether unfolding one call somewhere in s gives t.
pub open spec fn unfolds(fs: Functions, s: Term, t: Term) -> bool {
    exists|path: Seq<Step>| {
        &&& #[trigger] part(s, path) is Some
        &&& unfold(fs, part(s, path).unwrap()) is Some
        &&& t == replace(s, path, unfold(fs, part(s, path).unwrap()).unwrap())
    }
}

/// Whether unfolding n calls, one after another, can turn s into t.
pub open spec fn unfolds_in(fs: Functions, s: Term, t: Term, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        s == t
    } else {
        exists|u: Term| #[trigger] unfolds(fs, s, u) && unfolds_in(fs, u, t, (n - 1) as nat)
    }
}

/// Whether t is what is left of s when no more calls can be unfolded.
pub open spec fn normal_form(fs: Functions, s: Term, t: Term) -> bool {
    &&& exists|n: nat| unfolds_in(fs, s, t, n)
    &&& forall|u: Term| !unfolds(fs, t, u)
}

// -------------------------------------------------------------- Equations

/// The equation with a name, if there is one.
pub open spec fn lookup(s: State, eqn: Eqn) -> Option<Equation> {
    match eqn {
        Eqn::Fn(f, case) => if (f as int) < s.functions.len() {
            let d = s.functions[f as int];
            let v0 = Box::new(Term::Var(0));
            let (shape, body) = match case {
                Case::E => (Term::E, d.base),
                Case::Zero => (Term::Bit(false, v0), d.step0),
                Case::One => (Term::Bit(true, v0), d.step1),
            };
            Some(Equation { l: Term::Call(f, Box::new(shape), Box::new(Term::Var(1))), r: body })
        } else {
            None
        },
        Eqn::Thm(n) =>
            if (n as int) < s.theorems.len() { Some(s.theorems[n as int]) } else { None },
    }
}

/// What a fact says, if it's known or a valid term.
pub open spec fn says(s: State, fact: Fact) -> Option<Equation> {
    match fact {
        Fact::Eqn(eqn) => lookup(s, eqn),
        Fact::Term(t) =>
            if valid_term(t, s.functions.len()) { Some(Equation { l: t, r: t }) } else { None },
    }
}

// -------------------------------------------------------------- Induction

pub open spec fn has_v0(t: Term) -> bool
    decreases t,
{
    match t {
        Term::E => false,
        Term::Bit(_, rest) => has_v0(*rest),
        Term::Var(n) => n == 0,
        Term::Call(_, a, b) => has_v0(*a) || has_v0(*b),
    }
}

/// Whether all calls of f have v1 as their second argument.
pub open spec fn passes_v1(t: Term, f: u32) -> bool
    decreases t,
{
    match t {
        Term::E | Term::Var(_) => true,
        Term::Bit(_, rest) => passes_v1(*rest, f),
        Term::Call(g, a, b) =>
            (g == f ==> *b == Term::Var(1)) && passes_v1(*a, f) && passes_v1(*b, f),
    }
}

/// A part of f's definition, for the second argument p, with t in place of its
/// recursive calls, which are for v0. If p is v1, t is for any second argument.
pub open spec fn hypothesis(f: u32, p: Term, t: Term, body: Term) -> Term
    decreases body,
{
    match body {
        Term::E => body,
        Term::Bit(b, rest) => Term::Bit(b, Box::new(hypothesis(f, p, t, *rest))),
        Term::Var(n) => if n == 1 { p } else { body },
        Term::Call(g, a, b) => if g != f {
            let (a, b) = (hypothesis(f, p, t, *a), hypothesis(f, p, t, *b));
            Term::Call(g, Box::new(a), Box::new(b))
        } else if p == Term::Var(1) {
            subst(t, map![1u32 => hypothesis(f, p, t, *b)])
        } else {
            t
        },
    }
}

/// What a fact has to say for one case of an induction: t, for this shape of
/// v0, is what the body of f's definition gives.
pub open spec fn inductive_case(f: u32, p: Term, t: Term, shape: Term, body: Term) -> Equation {
    Equation { l: subst(t, map![0u32 => shape]), r: hypothesis(f, p, t, body) }
}

// --------------------------------------------------------------- Commands

/// What is known in s, and one more theorem.
pub open spec fn adding(s: State, theorem: Equation) -> State {
    State { theorems: s.theorems.push(theorem), ..s }
}

/// Whether t is a term with its part at a path replaced: by what an equation
/// turns it into, or if there is none, by its normal form.
pub open spec fn rewritten(
    s: State,
    term: Term,
    path: Seq<Step>,
    how: Option<Eqn>,
    t: Term,
) -> bool {
    match part(term, path) {
        None => false,
        Some(old) => match how {
            Some(eqn) => match lookup(s, eqn) {
                None => false,
                Some(eqn) => match apply(eqn, old) {
                    None => false,
                    Some(new) => t == replace(term, path, new),
                },
            },
            None => exists|new: Term| #[trigger] normal_form(s.functions, old, new)
                && t == replace(term, path, new),
        },
    }
}

/// Whether a command may take us from what is known in s to what is in t.
pub open spec fn allowed(s: State, command: Command, t: State) -> bool {
    let count = s.functions.len();
    match command {
        Command::Define(base, step0, step1) => {
            let d = Definition { base, step0, step1 };
            &&& valid_definition(d, count)
            &&& t == State { functions: s.functions.push(d), ..s }
        }
        Command::Rewrite(fact, path, how) => {
            &&& says(s, fact) is Some
            // The first step picks a side of the equation.
            &&& path.len() > 0
            &&& !(path[0] is S)
            &&& {
                let old = says(s, fact).unwrap();
                let rest = path.drop_first();
                if path[0] is A {
                    exists|l: Term| #[trigger] rewritten(s, old.l, rest, how, l)
                        && t == adding(s, Equation { l, ..old })
                } else {
                    exists|r: Term| #[trigger] rewritten(s, old.r, rest, how, r)
                        && t == adding(s, Equation { r, ..old })
                }
            }
        }
        Command::Induct(f, p, u, fact, fact0, fact1) => {
            let d = s.functions[f as int];
            let v0 = Box::new(Term::Var(0));
            &&& (f as int) < count
            &&& valid_term(p, count)
            &&& valid_term(u, count)
            // The parameter has to be the same for the whole induction.
            &&& p == Term::Var(1)
                || (!has_v0(p) && passes_v1(d.step0, f) && passes_v1(d.step1, f))
            &&& says(s, fact) == Some(inductive_case(f, p, u, Term::E, d.base))
            &&& says(s, fact0) == Some(inductive_case(f, p, u, Term::Bit(false, v0), d.step0))
            &&& says(s, fact1) == Some(inductive_case(f, p, u, Term::Bit(true, v0), d.step1))
            &&& t == adding(s, Equation { l: Term::Call(f, v0, Box::new(p)), r: u })
        }
        Command::Qed(eqn, l, r) => {
            &&& lookup(s, eqn) == Some(Equation { l, r })
            &&& t == s
        }
    }
}

/// Whether a program may take us from what is known in s to what is in t.
pub open spec fn runs(s: State, program: Program, t: State) -> bool
    decreases program.len(),
{
    if program.len() == 0 {
        s == t
    } else {
        exists|u: State| #[trigger] allowed(s, program[0], u) && runs(u, program.drop_first(), t)
    }
}

/// Whether a program follows the rules, and what is known at the end.
pub open spec fn accepted(program: Program, end: State) -> bool {
    runs(State { functions: seq![], theorems: seq![] }, program, end)
}

} // verus!
