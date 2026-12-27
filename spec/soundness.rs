//! The rules only ever add equations that are true.

use crate::language::*;
use crate::rules::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------ Values of terms

/// `vars`, but with the value x for the variable n.
pub open spec fn with(vars: Values, n: u32, x: Bits) -> Values {
    |m: u32| if m == n { x } else { vars(m) }
}

/// The values that the variables stand for after a substitution.
pub open spec fn under(fs: Functions, bindings: Bindings, vars: Values) -> Values {
    |n: u32| if bindings.dom().contains(n) { value(fs, bindings[n], vars) } else { vars(n) }
}

/// A term's value depends only on those of its variables.
pub proof fn same_vars(fs: Functions, t: Term, vars: Values, others: Values)
    requires forall|n: u32| #[trigger] vars(n) == #[trigger] others(n),
    ensures value(fs, t, vars) == value(fs, t, others),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => same_vars(fs, *rest, vars, others),
        Term::Call(_, a, b) => {
            same_vars(fs, *a, vars, others);
            same_vars(fs, *b, vars, others);
        }
        _ => {}
    }
}

/// Without v0 in a term, the value of v0 doesn't matter.
pub proof fn same_but_v0(fs: Functions, t: Term, vars: Values, others: Values)
    requires !has_v0(t), forall|n: u32| n != 0 ==> #[trigger] vars(n) == #[trigger] others(n),
    ensures value(fs, t, vars) == value(fs, t, others),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => same_but_v0(fs, *rest, vars, others),
        Term::Call(_, a, b) => {
            same_but_v0(fs, *a, vars, others);
            same_but_v0(fs, *b, vars, others);
        }
        _ => {}
    }
}

/// Substituting in a term is the same as changing what its variables stand for.
pub proof fn subst_value(fs: Functions, t: Term, bindings: Bindings, vars: Values)
    ensures value(fs, subst(t, bindings), vars) == value(fs, t, under(fs, bindings, vars)),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => subst_value(fs, *rest, bindings, vars),
        Term::Call(_, a, b) => {
            subst_value(fs, *a, bindings, vars);
            subst_value(fs, *b, bindings, vars);
        }
        _ => {}
    }
}

/// A part of a definition has the value that it has as a term.
pub proof fn body_value(fs: Functions, f: nat, x: Bits, p: Bits, t: Term, step: bool, vars: Values)
    requires
        valid_body(t, f, step),
        step ==> x.len() > 0 && vars(0) == x.drop_first(),
        vars(1) == p,
    ensures body(fs, f, x, p, t) == value(fs, t, vars),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => body_value(fs, f, x, p, *rest, step, vars),
        Term::Call(g, a, b) => {
            body_value(fs, f, x, p, *a, step, vars);
            body_value(fs, f, x, p, *b, step, vars);
        }
        _ => {}
    }
}

// --------------------------------------------------- Adding a function

/// Another function doesn't change those before it.
pub proof fn same_call(fs: Functions, d: Definition, f: nat, x: Bits, p: Bits)
    requires f < fs.len(),
    ensures call(fs.push(d), f, x, p) == call(fs, f, x, p),
    decreases f, x.len(), 1nat, Term::E,
{
    let def = fs[f as int];
    assert(fs.push(d)[f as int] == def);
    if x.len() == 0 {
        same_body(fs, d, f, x, p, def.base);
    } else if x[0] {
        same_body(fs, d, f, x, p, def.step1);
    } else {
        same_body(fs, d, f, x, p, def.step0);
    }
}

pub proof fn same_body(fs: Functions, d: Definition, f: nat, x: Bits, p: Bits, t: Term)
    requires f < fs.len(),
    ensures body(fs.push(d), f, x, p, t) == body(fs, f, x, p, t),
    decreases f, x.len(), 0nat, t,
{
    match t {
        Term::Bit(_, rest) => same_body(fs, d, f, x, p, *rest),
        Term::Call(g, a, b) => {
            same_body(fs, d, f, x, p, *a);
            same_body(fs, d, f, x, p, *b);
            if (g as nat) < f {
                same_call(fs, d, g as nat, body(fs, f, x, p, *a), body(fs, f, x, p, *b));
            } else if g as nat == f && x.len() > 0 {
                same_call(fs, d, f, x.drop_first(), body(fs, f, x, p, *b));
            }
        }
        _ => {}
    }
}

pub proof fn same_value(fs: Functions, d: Definition, t: Term, vars: Values)
    requires valid_term(t, fs.len()),
    ensures value(fs.push(d), t, vars) == value(fs, t, vars),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => same_value(fs, d, *rest, vars),
        Term::Call(f, a, b) => {
            same_value(fs, d, *a, vars);
            same_value(fs, d, *b, vars);
            same_call(fs, d, f as nat, value(fs, *a, vars), value(fs, *b, vars));
        }
        _ => {}
    }
}

// ------------------------------------------------------------ Matching

pub open spec fn extends(more: Bindings, bindings: Bindings) -> bool {
    forall|n: u32| #[trigger] bindings.dom().contains(n)
        ==> more.dom().contains(n) && more[n] == bindings[n]
}

/// Matching only adds bindings, and with them the pattern becomes the term.
pub proof fn matching_works(pattern: Term, t: Term, bindings: Bindings)
    requires matching(pattern, t, bindings) is Some,
    ensures
        extends(matching(pattern, t, bindings).unwrap(), bindings),
        forall|more: Bindings| #[trigger] extends(more, matching(pattern, t, bindings).unwrap())
            ==> subst(pattern, more) == t,
    decreases pattern,
{
    match (pattern, t) {
        (Term::Var(n), _) => assert(matching(pattern, t, bindings).unwrap().dom().contains(n)),
        (Term::Bit(_, p), Term::Bit(_, u)) => matching_works(*p, *u, bindings),
        (Term::Call(_, p, q), Term::Call(_, u, v)) => {
            let first = matching(*p, *u, bindings).unwrap();
            matching_works(*p, *u, bindings);
            matching_works(*q, *v, first);
            let second = matching(*q, *v, first).unwrap();
            assert forall|more: Bindings| #[trigger] extends(more, second)
                implies subst(pattern, more) == t by {
                assert(extends(more, first));
            }
        }
        _ => {}
    }
}

/// What a true equation turns a term into has the same value.
pub proof fn apply_value(fs: Functions, eqn: Equation, t: Term, vars: Values)
    requires is_true(fs, eqn.l, eqn.r), apply(eqn, t) is Some,
    ensures value(fs, apply(eqn, t).unwrap(), vars) == value(fs, t, vars),
{
    let left = matching(eqn.l, t, Map::empty());
    let (from, to, found) = if left is Some {
        (eqn.l, eqn.r, left)
    } else {
        (eqn.r, eqn.l, matching(eqn.r, t, Map::empty()))
    };
    let bindings = found.unwrap();
    matching_works(from, t, Map::empty());
    assert(extends(bindings, bindings));
    subst_value(fs, from, bindings, vars);
    subst_value(fs, to, bindings, vars);
    let instance = under(fs, bindings, vars);
    assert(value(fs, eqn.l, instance) == value(fs, eqn.r, instance));
}

/// Replacing a part by one with the same value keeps the value of the whole.
pub proof fn replace_value(fs: Functions, t: Term, path: Seq<Step>, new: Term, vars: Values)
    requires
        part(t, path) is Some,
        value(fs, part(t, path).unwrap(), vars) == value(fs, new, vars),
    ensures value(fs, replace(t, path, new), vars) == value(fs, t, vars),
    decreases path.len(),
{
    if path.len() > 0 {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(_, u)) => replace_value(fs, *u, rest, new, vars),
            (Step::A, Term::Call(_, a, _)) => replace_value(fs, *a, rest, new, vars),
            (Step::B, Term::Call(_, _, b)) => replace_value(fs, *b, rest, new, vars),
            _ => {}
        }
    }
}

// ----------------------------------------------------------- Unfolding

pub open spec fn valid_functions(fs: Functions) -> bool {
    forall|n: int| 0 <= n < fs.len() ==> valid_definition(#[trigger] fs[n], n as nat)
}

/// Unfolding a call keeps its value.
pub proof fn unfold_value(fs: Functions, t: Term, vars: Values)
    requires valid_functions(fs), unfold(fs, t) is Some,
    ensures value(fs, unfold(fs, t).unwrap(), vars) == value(fs, t, vars),
{
    if let Term::Call(f, a, b) = t {
        let d = fs[f as int];
        let (x, p) = (value(fs, *a, vars), value(fs, *b, vars));
        assert(valid_definition(d, f as nat));
        let (step, body_, bindings) = match *a {
            Term::Bit(bit, rest) => {
                assert(x[0] == bit && x.drop_first() =~= value(fs, *rest, vars));
                (true, if bit { d.step1 } else { d.step0 }, map![0u32 => *rest, 1u32 => *b])
            }
            _ => (false, d.base, map![1u32 => *b]),
        };
        assert(value(fs, t, vars) == body(fs, f as nat, x, p, body_));
        body_value(fs, f as nat, x, p, body_, step, under(fs, bindings, vars));
        subst_value(fs, body_, bindings, vars);
    }
}

pub proof fn unfolds_value(fs: Functions, s: Term, t: Term, n: nat, vars: Values)
    requires valid_functions(fs), unfolds_in(fs, s, t, n),
    ensures value(fs, s, vars) == value(fs, t, vars),
    decreases n,
{
    if n > 0 {
        let u = choose|u: Term| #[trigger] unfolds(fs, s, u) && unfolds_in(fs, u, t, (n - 1) as nat);
        let path = choose|path: Seq<Step>| {
            &&& #[trigger] part(s, path) is Some
            &&& unfold(fs, part(s, path).unwrap()) is Some
            &&& u == replace(s, path, unfold(fs, part(s, path).unwrap()).unwrap())
        };
        let old = part(s, path).unwrap();
        unfold_value(fs, old, vars);
        replace_value(fs, s, path, unfold(fs, old).unwrap(), vars);
        unfolds_value(fs, u, t, (n - 1) as nat, vars);
    }
}

// ----------------------------------------------------------- Induction

/// The claim of an induction for a string x: f's value for it, and for what p
/// stands for, is t's, whatever the other variables are.
pub open spec fn claim(fs: Functions, f: u32, p: Term, t: Term, x: Bits) -> bool {
    forall|vars: Values| call(fs, f as nat, x, #[trigger] value(fs, p, vars))
        == value(fs, t, with(vars, 0, x))
}

/// With t in place of the recursive calls, a step has the value of f's own, if
/// the claim holds for the rest of the string.
pub proof fn hypothesis_value(
    fs: Functions, f: u32, p: Term, t: Term, x: Bits, body_: Term, step: bool, vars: Values,
)
    requires
        valid_body(body_, f as nat, step),
        step ==> x.len() > 0 && vars(0) == x.drop_first() && claim(fs, f, p, t, x.drop_first()),
        p == Term::Var(1) || passes_v1(body_, f),
    ensures
        value(fs, hypothesis(f, p, t, body_), vars)
            == body(fs, f as nat, x, value(fs, p, vars), body_),
    decreases body_,
{
    let q = value(fs, p, vars);
    match body_ {
        Term::Bit(_, rest) => hypothesis_value(fs, f, p, t, x, *rest, step, vars),
        Term::Call(g, a, b) => {
            hypothesis_value(fs, f, p, t, x, *b, step, vars);
            if g != f {
                hypothesis_value(fs, f, p, t, x, *a, step, vars);
            } else if p == Term::Var(1) {
                // The claim, for the second argument of this call.
                let second = hypothesis(f, p, t, *b);
                let y = value(fs, second, vars);
                let bindings = map![1u32 => second];
                let there = with(vars, 1, y);
                subst_value(fs, t, bindings, vars);
                assert(value(fs, p, there) == y);
                same_vars(fs, t, under(fs, bindings, vars), with(there, 0, x.drop_first()));
            } else {
                // The claim itself, since the second argument is the same.
                assert(call(fs, f as nat, x.drop_first(), q)
                    == value(fs, t, with(vars, 0, x.drop_first())));
                same_vars(fs, t, vars, with(vars, 0, x.drop_first()));
            }
        }
        _ => {}
    }
}

/// The claim holds for every string.
pub proof fn induction(fs: Functions, f: u32, p: Term, t: Term, x: Bits)
    requires
        valid_functions(fs),
        (f as int) < fs.len(),
        p == Term::Var(1)
            || (!has_v0(p) && passes_v1(fs[f as int].step0, f) && passes_v1(fs[f as int].step1, f)),
        ({
            let d = fs[f as int];
            let v0 = Box::new(Term::Var(0));
            let base = inductive_case(f, p, t, Term::E, d.base);
            let step0 = inductive_case(f, p, t, Term::Bit(false, v0), d.step0);
            let step1 = inductive_case(f, p, t, Term::Bit(true, v0), d.step1);
            is_true(fs, base.l, base.r) && is_true(fs, step0.l, step0.r)
                && is_true(fs, step1.l, step1.r)
        }),
    ensures claim(fs, f, p, t, x),
    decreases x.len(),
{
    let d = fs[f as int];
    assert(valid_definition(d, f as nat));
    if x.len() > 0 {
        induction(fs, f, p, t, x.drop_first());
    }
    let (step, body_, shape) = if x.len() == 0 {
        (false, d.base, Term::E)
    } else {
        (true, if x[0] { d.step1 } else { d.step0 }, Term::Bit(x[0], Box::new(Term::Var(0))))
    };
    assert forall|vars: Values| call(fs, f as nat, x, #[trigger] value(fs, p, vars))
        == value(fs, t, with(vars, 0, x)) by {
        // In the facts, v0 stands for the rest of the string.
        let rest = if step { x.drop_first() } else { x };
        let there = with(vars, 0, rest);
        let fact = inductive_case(f, p, t, shape, body_);
        assert(value(fs, fact.l, there) == value(fs, fact.r, there));
        // Their left side is t for x.
        let bindings = map![0u32 => shape];
        subst_value(fs, t, bindings, there);
        assert(value(fs, Term::Var(0), there) == rest);
        assert(value(fs, shape, there) =~= x);
        same_vars(fs, t, under(fs, bindings, there), with(vars, 0, x));
        // Their right side is f's definition, for the same second argument.
        if p != Term::Var(1) {
            same_but_v0(fs, p, vars, there);
        }
        if !step { base_passes_v1(d.base, f as nat, f); }
        hypothesis_value(fs, f, p, t, x, body_, step, there);
    }
}

/// A base doesn't call its own function at all.
pub proof fn base_passes_v1(t: Term, n: nat, f: u32)
    requires valid_body(t, n, false), f as nat == n,
    ensures passes_v1(t, f),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => base_passes_v1(*rest, n, f),
        Term::Call(_, a, b) => {
            base_passes_v1(*a, n, f);
            base_passes_v1(*b, n, f);
        }
        _ => {}
    }
}

// ------------------------------------------------------------ The rules

/// Everything known is well-formed and true.
pub open spec fn good(s: State) -> bool {
    &&& valid_functions(s.functions)
    &&& forall|n: int| 0 <= n < s.theorems.len() ==> good_equation(s.functions, #[trigger] s.theorems[n])
}

pub open spec fn good_equation(fs: Functions, eqn: Equation) -> bool {
    valid_term(eqn.l, fs.len()) && valid_term(eqn.r, fs.len()) && is_true(fs, eqn.l, eqn.r)
}

pub proof fn valid_in_a_term(t: Term, n: nat, step: bool, count: nat)
    requires valid_body(t, n, step), n < count,
    ensures valid_term(t, count),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => valid_in_a_term(*rest, n, step, count),
        Term::Call(_, a, b) => {
            valid_in_a_term(*a, n, step, count);
            valid_in_a_term(*b, n, step, count);
        }
        _ => {}
    }
}

/// A function's own equations, and the theorems, are good.
pub proof fn lookup_good(s: State, eqn: Eqn)
    requires good(s), lookup(s, eqn) is Some,
    ensures good_equation(s.functions, lookup(s, eqn).unwrap()),
{
    let fs = s.functions;
    let found = lookup(s, eqn).unwrap();
    if let Eqn::Fn(f, case) = eqn {
        let d = fs[f as int];
        assert(valid_definition(d, f as nat));
        valid_in_a_term(found.r, f as nat, !(case is E), fs.len());
        reveal_with_fuel(valid_term, 4);
        assert(valid_term(found.l, fs.len()));
        assert forall|vars: Values| #[trigger] value(fs, found.l, vars) == value(fs, found.r, vars) by {
            // This is one unfolding, where the variables stay as they are.
            unfold_value(fs, found.l, vars);
            let v0 = Term::Var(0);
            let bindings = if case is E {
                map![1u32 => Term::Var(1)]
            } else {
                map![0u32 => v0, 1u32 => Term::Var(1)]
            };
            subst_value(fs, found.r, bindings, vars);
            same_vars(fs, found.r, under(fs, bindings, vars), vars);
        }
    }
}

pub proof fn says_good(s: State, fact: Fact)
    requires good(s), says(s, fact) is Some,
    ensures good_equation(s.functions, says(s, fact).unwrap()),
{
    if let Fact::Eqn(eqn) = fact {
        lookup_good(s, eqn);
    }
}

// Every way of making a term from valid ones gives a valid one.

pub proof fn subst_valid(t: Term, bindings: Bindings, count: nat)
    requires
        valid_term(t, count),
        forall|n: u32| #[trigger] bindings.dom().contains(n) ==> valid_term(bindings[n], count),
    ensures valid_term(subst(t, bindings), count),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => subst_valid(*rest, bindings, count),
        Term::Call(_, a, b) => {
            subst_valid(*a, bindings, count);
            subst_valid(*b, bindings, count);
        }
        _ => {}
    }
}

pub proof fn matching_valid(pattern: Term, t: Term, bindings: Bindings, count: nat)
    requires
        valid_term(t, count),
        matching(pattern, t, bindings) is Some,
        forall|n: u32| #[trigger] bindings.dom().contains(n) ==> valid_term(bindings[n], count),
    ensures
        forall|n: u32| #[trigger] matching(pattern, t, bindings).unwrap().dom().contains(n)
            ==> valid_term(matching(pattern, t, bindings).unwrap()[n], count),
    decreases pattern,
{
    match (pattern, t) {
        (Term::Bit(_, p), Term::Bit(_, u)) => matching_valid(*p, *u, bindings, count),
        (Term::Call(_, p, q), Term::Call(_, u, v)) => {
            matching_valid(*p, *u, bindings, count);
            matching_valid(*q, *v, matching(*p, *u, bindings).unwrap(), count);
        }
        _ => {}
    }
}

pub proof fn part_valid(t: Term, path: Seq<Step>, count: nat)
    requires valid_term(t, count), part(t, path) is Some,
    ensures valid_term(part(t, path).unwrap(), count),
    decreases path.len(),
{
    if path.len() > 0 {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(_, u)) => part_valid(*u, rest, count),
            (Step::A, Term::Call(_, a, _)) => part_valid(*a, rest, count),
            (Step::B, Term::Call(_, _, b)) => part_valid(*b, rest, count),
            _ => {}
        }
    }
}

pub proof fn replace_valid(t: Term, path: Seq<Step>, new: Term, count: nat)
    requires valid_term(t, count), valid_term(new, count),
    ensures valid_term(replace(t, path, new), count),
    decreases path.len(),
{
    if path.len() > 0 {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(_, u)) => replace_valid(*u, rest, new, count),
            (Step::A, Term::Call(_, a, _)) => replace_valid(*a, rest, new, count),
            (Step::B, Term::Call(_, _, b)) => replace_valid(*b, rest, new, count),
            _ => {}
        }
    }
}

pub proof fn unfold_valid(fs: Functions, t: Term)
    requires valid_functions(fs), valid_term(t, fs.len()), unfold(fs, t) is Some,
    ensures valid_term(unfold(fs, t).unwrap(), fs.len()),
{
    if let Term::Call(f, a, b) = t {
        let d = fs[f as int];
        assert(valid_definition(d, f as nat));
        match *a {
            Term::Bit(bit, rest) => {
                let body = if bit { d.step1 } else { d.step0 };
                valid_in_a_term(body, f as nat, true, fs.len());
                assert(valid_term(*a, fs.len()));
                assert(valid_term(*rest, fs.len()) && valid_term(*b, fs.len()));
                subst_valid(body, map![0u32 => *rest, 1u32 => *b], fs.len());
            }
            _ => {
                valid_in_a_term(d.base, f as nat, false, fs.len());
                subst_valid(d.base, map![1u32 => *b], fs.len());
            }
        }
    }
}

pub proof fn unfolds_valid(fs: Functions, s: Term, t: Term, n: nat)
    requires valid_functions(fs), valid_term(s, fs.len()), unfolds_in(fs, s, t, n),
    ensures valid_term(t, fs.len()),
    decreases n,
{
    if n > 0 {
        let u = choose|u: Term| #[trigger] unfolds(fs, s, u) && unfolds_in(fs, u, t, (n - 1) as nat);
        let path = choose|path: Seq<Step>| {
            &&& #[trigger] part(s, path) is Some
            &&& unfold(fs, part(s, path).unwrap()) is Some
            &&& u == replace(s, path, unfold(fs, part(s, path).unwrap()).unwrap())
        };
        let old = part(s, path).unwrap();
        part_valid(s, path, fs.len());
        unfold_valid(fs, old);
        replace_valid(s, path, unfold(fs, old).unwrap(), fs.len());
        unfolds_valid(fs, u, t, (n - 1) as nat);
    }
}

/// Rewriting keeps a term valid, and keeps its value.
pub proof fn rewritten_good(s: State, term: Term, path: Seq<Step>, how: Option<Eqn>, t: Term)
    requires good(s), valid_term(term, s.functions.len()), rewritten(s, term, path, how, t),
    ensures valid_term(t, s.functions.len()), is_true(s.functions, term, t),
{
    let fs = s.functions;
    let old = part(term, path).unwrap();
    part_valid(term, path, fs.len());
    match how {
        Some(name) => {
            let eqn = lookup(s, name).unwrap();
            let new = apply(eqn, old).unwrap();
            lookup_good(s, name);
            let left = matching(eqn.l, old, Map::empty());
            if left is Some {
                matching_valid(eqn.l, old, Map::empty(), fs.len());
                subst_valid(eqn.r, left.unwrap(), fs.len());
            } else {
                matching_valid(eqn.r, old, Map::empty(), fs.len());
                subst_valid(eqn.l, matching(eqn.r, old, Map::empty()).unwrap(), fs.len());
            }
            replace_valid(term, path, new, fs.len());
            assert forall|vars: Values| #[trigger] value(fs, term, vars) == value(fs, t, vars) by {
                apply_value(fs, eqn, old, vars);
                replace_value(fs, term, path, new, vars);
            }
        }
        None => {
            let new = choose|new: Term| #[trigger] normal_form(fs, old, new)
                && t == replace(term, path, new);
            let n = choose|n: nat| unfolds_in(fs, old, new, n);
            unfolds_valid(fs, old, new, n);
            replace_valid(term, path, new, fs.len());
            assert forall|vars: Values| #[trigger] value(fs, term, vars) == value(fs, t, vars) by {
                unfolds_value(fs, old, new, n, vars);
                replace_value(fs, term, path, new, vars);
            }
        }
    }
}

/// Every command keeps all that is known true.
pub proof fn allowed_good(s: State, command: Command, t: State)
    requires good(s), allowed(s, command, t),
    ensures good(t),
{
    let fs = s.functions;
    match command {
        Command::Define(base, step0, step1) => {
            let d = Definition { base, step0, step1 };
            assert forall|n: int| 0 <= n < t.theorems.len()
                implies good_equation(t.functions, #[trigger] t.theorems[n]) by {
                let eqn = s.theorems[n];
                assert(good_equation(fs, eqn));
                more_functions(eqn.l, fs.len(), t.functions.len());
                more_functions(eqn.r, fs.len(), t.functions.len());
                still_true(fs, d, eqn.l, eqn.r);
            }
        }
        Command::Rewrite(fact, path, how) => {
            let old = says(s, fact).unwrap();
            let rest = path.drop_first();
            says_good(s, fact);
            let new = if path[0] is A {
                let l = choose|l: Term| #[trigger] rewritten(s, old.l, rest, how, l)
                    && t == adding(s, Equation { l, ..old });
                rewritten_good(s, old.l, rest, how, l);
                Equation { l, ..old }
            } else {
                let r = choose|r: Term| #[trigger] rewritten(s, old.r, rest, how, r)
                    && t == adding(s, Equation { r, ..old });
                rewritten_good(s, old.r, rest, how, r);
                Equation { r, ..old }
            };
            assert forall|vars: Values| #[trigger] value(fs, new.l, vars) == value(fs, new.r, vars) by {
                assert(value(fs, old.l, vars) == value(fs, old.r, vars));
                if path[0] is A {
                    assert(value(fs, old.l, vars) == value(fs, new.l, vars));
                } else {
                    assert(value(fs, old.r, vars) == value(fs, new.r, vars));
                }
            }
            assert(good_equation(fs, new));
        }
        Command::Induct(f, p, u, fact, fact0, fact1) => {
            says_good(s, fact);
            says_good(s, fact0);
            says_good(s, fact1);
            let l = Term::Call(f, Box::new(Term::Var(0)), Box::new(p));
            assert forall|vars: Values| #[trigger] value(fs, l, vars) == value(fs, u, vars) by {
                let x = vars(0);
                induction(fs, f, p, u, x);
                assert(value(fs, Term::Var(0), vars) == x);
                assert(call(fs, f as nat, x, value(fs, p, vars)) == value(fs, u, with(vars, 0, x)));
                same_vars(fs, u, with(vars, 0, x), vars);
            }
            assert(valid_term(Term::Var(0), fs.len()));
            assert(good_equation(fs, Equation { l, r: u }));
        }
        Command::Qed(..) => {}
    }
}

pub proof fn more_functions(t: Term, count: nat, more: nat)
    requires valid_term(t, count), count <= more,
    ensures valid_term(t, more),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => more_functions(*rest, count, more),
        Term::Call(_, a, b) => {
            more_functions(*a, count, more);
            more_functions(*b, count, more);
        }
        _ => {}
    }
}

/// What is true stays true when a function is added.
pub proof fn still_true(fs: Functions, d: Definition, l: Term, r: Term)
    requires valid_term(l, fs.len()), valid_term(r, fs.len()), is_true(fs, l, r),
    ensures is_true(fs.push(d), l, r),
{
    assert forall|vars: Values| #[trigger] value(fs.push(d), l, vars) == value(fs.push(d), r, vars) by {
        same_value(fs, d, l, vars);
        same_value(fs, d, r, vars);
        assert(value(fs, l, vars) == value(fs, r, vars));
    }
}

/// What a program states is true, and what was known stays true, to the end.
pub proof fn runs_good(s: State, program: Program, end: State)
    requires good(s), runs(s, program, end),
    ensures
        good(end),
        forall|l: Term, r: Term| good_equation(s.functions, Equation { l, r })
            ==> #[trigger] is_true(end.functions, l, r),
        forall|l: Term, r: Term| #[trigger] states(program, l, r)
            ==> is_true(end.functions, l, r),
    decreases program.len(),
{
    if program.len() > 0 {
        let rest = program.drop_first();
        let next = choose|next: State| #[trigger] allowed(s, program[0], next) && runs(next, rest, end);
        allowed_good(s, program[0], next);
        runs_good(next, rest, end);
        assert forall|l: Term, r: Term| good_equation(s.functions, Equation { l, r })
            implies #[trigger] is_true(end.functions, l, r) by {
            if let Command::Define(base, step0, step1) = program[0] {
                let d = Definition { base, step0, step1 };
                more_functions(l, s.functions.len(), next.functions.len());
                more_functions(r, s.functions.len(), next.functions.len());
                still_true(s.functions, d, l, r);
            }
            assert(good_equation(next.functions, Equation { l, r }));
        }
        assert forall|l: Term, r: Term| #[trigger] states(program, l, r)
            implies is_true(end.functions, l, r) by {
            let i = choose|i: int| 0 <= i < program.len() && match #[trigger] program[i] {
                Command::Qed(_, a, b) => a == l && b == r,
                _ => false,
            };
            if i == 0 {
                if let Command::Qed(eqn, _, _) = program[0] {
                    lookup_good(s, eqn);
                }
                assert(good_equation(s.functions, Equation { l, r }));
            } else {
                assert(rest[i - 1] == program[i]);
                assert(states(rest, l, r));
            }
        }
    }
}

/// The rules are sound: if a program follows them, every equation that it
/// states is true.
pub proof fn sound(program: Program, end: State)
    requires accepted(program, end),
    ensures
        forall|l: Term, r: Term| #[trigger] states(program, l, r)
            ==> is_true(end.functions, l, r),
{
    runs_good(State { functions: seq![], theorems: seq![] }, program, end);
}

/// What a program defines is all that is added to the functions.
proof fn runs_defines(s: State, program: Program, end: State)
    requires runs(s, program, end),
    ensures end.functions == s.functions + functions_of(program),
    decreases program.len(),
{
    if program.len() == 0 {
        assert(s.functions + functions_of(program) =~= s.functions);
    } else {
        let rest = program.drop_first();
        let next = choose|next: State| #[trigger] allowed(s, program[0], next) && runs(next, rest, end);
        runs_defines(next, rest, end);
        assert(next.functions + functions_of(rest) =~= s.functions + functions_of(program));
    }
}

/// So everything that a program states is true, if it follows the rules.
pub proof fn all_is_true(program: Program, end: State)
    requires accepted(program, end),
    ensures all_true(program), end.functions == functions_of(program),
{
    sound(program, end);
    runs_defines(State { functions: seq![], theorems: seq![] }, program, end);
    assert(end.functions =~= functions_of(program));
}

/// More functions after the same ones don't change the value of a term that
/// doesn't call them.
proof fn same_value_with_more(fs: Functions, more: Functions, t: Term, vars: Values)
    requires valid_term(t, fs.len()),
    ensures value(fs + more, t, vars) == value(fs, t, vars),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(fs + more =~= fs);
    } else {
        let (some, last) = (more.drop_last(), more.last());
        same_value_with_more(fs, some, t, vars);
        more_functions(t, fs.len(), (fs + some).len());
        same_value(fs + some, last, t, vars);
        assert(fs + more =~= (fs + some).push(last));
    }
}

/// And so not whether an equation is true.
pub proof fn true_without_more(fs: Functions, more: Functions, l: Term, r: Term)
    requires valid_term(l, fs.len()), valid_term(r, fs.len()), is_true(fs + more, l, r),
    ensures is_true(fs, l, r),
{
    assert forall|vars: Values| #[trigger] value(fs, l, vars) == value(fs, r, vars) by {
        same_value_with_more(fs, more, l, vars);
        same_value_with_more(fs, more, r, vars);
        assert(value(fs + more, l, vars) == value(fs + more, r, vars));
    }
}

pub proof fn true_with_more(fs: Functions, more: Functions, l: Term, r: Term)
    requires valid_term(l, fs.len()), valid_term(r, fs.len()), is_true(fs, l, r),
    ensures is_true(fs + more, l, r),
{
    assert forall|vars: Values| #[trigger] value(fs + more, l, vars) == value(fs + more, r, vars) by {
        same_value_with_more(fs, more, l, vars);
        same_value_with_more(fs, more, r, vars);
        assert(value(fs, l, vars) == value(fs, r, vars));
    }
}

/// A command at the end adds its function, if it defines one.
pub proof fn functions_push(program: Program, command: Command)
    ensures functions_of(program.push(command)) == functions_of(program) + match command {
        Command::Define(base, step0, step1) => seq![Definition { base, step0, step1 }],
        _ => seq![],
    },
    decreases program.len(),
{
    let more = program.push(command);
    if program.len() == 0 {
        let none: Program = seq![];
        assert(program =~= none && more.drop_first() =~= none);
        assert(functions_of(none) =~= seq![]);
        assert(more[0] == command);
        assert(functions_of(more) =~= functions_of(program) + match command {
            Command::Define(base, step0, step1) => seq![Definition { base, step0, step1 }],
            _ => seq![],
        });
    } else {
        assert(more.drop_first() =~= program.drop_first().push(command));
        functions_push(program.drop_first(), command);
        assert(functions_of(more) =~= functions_of(program) + match command {
            Command::Define(base, step0, step1) => seq![Definition { base, step0, step1 }],
            _ => seq![],
        });
    }
}

} // verus!
