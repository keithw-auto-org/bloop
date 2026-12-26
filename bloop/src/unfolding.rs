//! Facts about unfolding calls, which justify the evaluator's shortcuts. They
//! are about the rules, not about how the evaluator works.

use crate::language::*;
use crate::proof::with_bits;
use crate::rules::*;
use vstd::prelude::*;

verus! {

/// Whether unfolding some calls, one after another, can turn s into t.
pub open spec fn reaches(fs: Functions, s: Term, t: Term) -> bool {
    exists|n: nat| unfolds_in(fs, s, t, n)
}

pub proof fn reaches_itself(fs: Functions, t: Term)
    ensures reaches(fs, t, t),
{
    assert(unfolds_in(fs, t, t, 0));
}

pub proof fn reaches_by_one(fs: Functions, s: Term, t: Term)
    requires unfolds(fs, s, t),
    ensures reaches(fs, s, t),
{
    assert(unfolds_in(fs, t, t, 0));
    assert(unfolds_in(fs, s, t, 1));
}

proof fn one_after_another(fs: Functions, s: Term, t: Term, u: Term, m: nat, n: nat)
    requires unfolds_in(fs, s, t, m), unfolds_in(fs, t, u, n),
    ensures unfolds_in(fs, s, u, m + n),
    decreases m,
{
    if m > 0 {
        let next = choose|v: Term| #[trigger] unfolds(fs, s, v) && unfolds_in(fs, v, t, (m - 1) as nat);
        one_after_another(fs, next, t, u, (m - 1) as nat, n);
        assert((m - 1) as nat + n == (m + n - 1) as nat);
    }
}

pub proof fn reaches_further(fs: Functions, s: Term, t: Term, u: Term)
    requires reaches(fs, s, t), reaches(fs, t, u),
    ensures reaches(fs, s, u),
{
    let m = choose|m: nat| unfolds_in(fs, s, t, m);
    let n = choose|n: nat| unfolds_in(fs, t, u, n);
    one_after_another(fs, s, t, u, m, n);
}

/// A call becomes what its function's definition says.
pub proof fn reaches_body(fs: Functions, t: Term)
    requires unfold(fs, t) is Some,
    ensures reaches(fs, t, unfold(fs, t).unwrap()),
{
    let here: Seq<Step> = seq![];
    assert(part(t, here) == Some(t));
    assert(replace(t, here, unfold(fs, t).unwrap()) == unfold(fs, t).unwrap());
    assert(unfolds(fs, t, unfold(fs, t).unwrap()));
    reaches_by_one(fs, t, unfold(fs, t).unwrap());
}

// ------------------------------------------------------ Inside other terms

/// A term with t at one step inside it.
pub open spec fn around(step: Step, outer: Term, t: Term) -> Term {
    match (step, outer) {
        (Step::S, Term::Bit(b, _)) => Term::Bit(b, Box::new(t)),
        (Step::A, Term::Call(f, _, b)) => Term::Call(f, Box::new(t), b),
        (Step::B, Term::Call(f, a, _)) => Term::Call(f, a, Box::new(t)),
        _ => outer,
    }
}

/// Whether a term has a part one step inside it.
pub open spec fn has_step(step: Step, outer: Term) -> bool {
    match step {
        Step::S => outer is Bit,
        _ => outer is Call,
    }
}

proof fn unfolds_inside(fs: Functions, step: Step, outer: Term, s: Term, t: Term)
    requires has_step(step, outer), unfolds(fs, s, t),
    ensures unfolds(fs, around(step, outer, s), around(step, outer, t)),
{
    let path = choose|path: Seq<Step>| {
        &&& #[trigger] part(s, path) is Some
        &&& unfold(fs, part(s, path).unwrap()) is Some
        &&& t == replace(s, path, unfold(fs, part(s, path).unwrap()).unwrap())
    };
    let longer = seq![step] + path;
    assert(longer.drop_first() =~= path);
    assert(part(around(step, outer, s), longer) == part(s, path));
}

proof fn unfolds_inside_in(fs: Functions, step: Step, outer: Term, s: Term, t: Term, n: nat)
    requires has_step(step, outer), unfolds_in(fs, s, t, n),
    ensures unfolds_in(fs, around(step, outer, s), around(step, outer, t), n),
    decreases n,
{
    if n > 0 {
        let u = choose|u: Term| #[trigger] unfolds(fs, s, u) && unfolds_in(fs, u, t, (n - 1) as nat);
        unfolds_inside(fs, step, outer, s, u);
        unfolds_inside_in(fs, step, outer, u, t, (n - 1) as nat);
    }
}

/// What a part reaches, the whole term does around it.
pub proof fn reaches_inside(fs: Functions, step: Step, outer: Term, s: Term, t: Term)
    requires has_step(step, outer), reaches(fs, s, t),
    ensures reaches(fs, around(step, outer, s), around(step, outer, t)),
{
    let n = choose|n: nat| unfolds_in(fs, s, t, n);
    unfolds_inside_in(fs, step, outer, s, t, n);
}

pub proof fn reaches_after_bits(fs: Functions, bits: Bits, s: Term, t: Term)
    requires reaches(fs, s, t),
    ensures reaches(fs, with_bits(bits, s), with_bits(bits, t)),
    decreases bits.len(),
{
    if bits.len() > 0 {
        let (u, v) = (with_bits(bits.drop_first(), s), with_bits(bits.drop_first(), t));
        reaches_after_bits(fs, bits.drop_first(), s, t);
        reaches_inside(fs, Step::S, Term::Bit(bits[0], Box::new(u)), u, v);
    }
}

pub proof fn reaches_in_call(fs: Functions, f: u32, a: Term, b: Term, c: Term, d: Term)
    requires reaches(fs, a, c), reaches(fs, b, d),
    ensures
        reaches(fs, Term::Call(f, Box::new(a), Box::new(b)), Term::Call(f, Box::new(c), Box::new(d))),
{
    let first = Term::Call(f, Box::new(a), Box::new(b));
    let second = Term::Call(f, Box::new(c), Box::new(b));
    reaches_inside(fs, Step::A, first, a, c);
    reaches_inside(fs, Step::B, second, b, d);
    reaches_further(fs, first, second, Term::Call(f, Box::new(c), Box::new(d)));
}

// ------------------------------------------------------- With other values

/// Whether a term has no variables but v0 and v1.
pub open spec fn only_v0_v1(t: Term) -> bool
    decreases t,
{
    match t {
        Term::E => true,
        Term::Var(x) => x <= 1,
        Term::Bit(_, rest) => only_v0_v1(*rest),
        Term::Call(_, a, b) => only_v0_v1(*a) && only_v0_v1(*b),
    }
}

proof fn body_only_v0_v1(t: Term, n: nat, step: bool)
    requires valid_body(t, n, step),
    ensures only_v0_v1(t), !step ==> !has_v0(t),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => body_only_v0_v1(*rest, n, step),
        Term::Call(_, a, b) => {
            body_only_v0_v1(*a, n, step);
            body_only_v0_v1(*b, n, step);
        }
        _ => {}
    }
}

/// Substituting twice in a body is substituting once, with the changed terms.
proof fn subst_twice(t: Term, first: Bindings, then: Bindings, both: Bindings)
    requires
        only_v0_v1(t),
        first.dom().contains(1), both.dom().contains(1), both[1] == subst(first[1], then),
        has_v0(t) ==> first.dom().contains(0) && both.dom().contains(0)
            && both[0] == subst(first[0], then),
    ensures subst(subst(t, first), then) == subst(t, both),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => subst_twice(*rest, first, then, both),
        Term::Call(_, a, b) => {
            subst_twice(*a, first, then, both);
            subst_twice(*b, first, then, both);
        }
        Term::Var(x) => assert(x == 0 || x == 1),
        _ => {}
    }
}

/// A call that can be unfolded still can with other terms for its variables.
proof fn unfold_subst(fs: Functions, t: Term, bindings: Bindings)
    requires crate::soundness::valid_functions(fs), unfold(fs, t) is Some,
    ensures unfold(fs, subst(t, bindings)) == Some(subst(unfold(fs, t).unwrap(), bindings)),
{
    if let Term::Call(f, a, b) = t {
        let d = fs[f as int];
        assert(valid_definition(d, f as nat));
        let c = subst(*b, bindings);
        match *a {
            Term::Bit(bit, rest) => {
                let body = if bit { d.step1 } else { d.step0 };
                body_only_v0_v1(body, f as nat, true);
                let u = subst(*rest, bindings);
                subst_twice(body, map![0u32 => *rest, 1u32 => *b], bindings,
                    map![0u32 => u, 1u32 => c]);
                assert(subst(*a, bindings) == Term::Bit(bit, Box::new(u)));
                assert(subst(t, bindings) == Term::Call(f, Box::new(subst(*a, bindings)), Box::new(c)));
            }
            _ => {
                body_only_v0_v1(d.base, f as nat, false);
                subst_twice(d.base, map![1u32 => *b], bindings, map![1u32 => c]);
                assert(*a is E && subst(*a, bindings) is E);
                assert(subst(t, bindings) == Term::Call(f, Box::new(subst(*a, bindings)), Box::new(c)));
            }
        }
    }
}

proof fn part_subst(t: Term, path: Seq<Step>, new: Term, bindings: Bindings)
    requires part(t, path) is Some,
    ensures
        part(subst(t, bindings), path) == Some(subst(part(t, path).unwrap(), bindings)),
        replace(subst(t, bindings), path, subst(new, bindings))
            == subst(replace(t, path, new), bindings),
    decreases path.len(),
{
    if path.len() > 0 {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(_, u)) => part_subst(*u, rest, new, bindings),
            (Step::A, Term::Call(_, a, _)) => part_subst(*a, rest, new, bindings),
            (Step::B, Term::Call(_, _, b)) => part_subst(*b, rest, new, bindings),
            _ => {}
        }
    }
}

proof fn unfolds_subst_in(fs: Functions, s: Term, t: Term, bindings: Bindings, n: nat)
    requires crate::soundness::valid_functions(fs), unfolds_in(fs, s, t, n),
    ensures unfolds_in(fs, subst(s, bindings), subst(t, bindings), n),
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
        unfold_subst(fs, old, bindings);
        part_subst(s, path, unfold(fs, old).unwrap(), bindings);
        assert(part(subst(s, bindings), path) is Some);
        assert(unfolds(fs, subst(s, bindings), subst(u, bindings)));
        unfolds_subst_in(fs, u, t, bindings, (n - 1) as nat);
    }
}

/// What a term reaches, it does for any terms in place of its variables. This
/// is why a leap is right: it's worked out with v0 for the bits that follow.
pub proof fn reaches_subst(fs: Functions, s: Term, t: Term, bindings: Bindings)
    requires crate::soundness::valid_functions(fs), reaches(fs, s, t),
    ensures reaches(fs, subst(s, bindings), subst(t, bindings)),
{
    let n = choose|n: nat| unfolds_in(fs, s, t, n);
    unfolds_subst_in(fs, s, t, bindings, n);
}

// ------------------------------------------------- When nothing is left

/// Whether no call in a term can be unfolded.
pub open spec fn settled(fs: Functions, t: Term) -> bool
    decreases t,
{
    match t {
        Term::E | Term::Var(_) => true,
        Term::Bit(_, rest) => settled(fs, *rest),
        Term::Call(_, a, b) => unfold(fs, t) is None && settled(fs, *a) && settled(fs, *b),
    }
}

proof fn settled_part(fs: Functions, t: Term, path: Seq<Step>)
    requires settled(fs, t), part(t, path) is Some,
    ensures unfold(fs, part(t, path).unwrap()) is None,
    decreases path.len(),
{
    if path.len() > 0 {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(_, u)) => settled_part(fs, *u, rest),
            (Step::A, Term::Call(_, a, _)) => settled_part(fs, *a, rest),
            (Step::B, Term::Call(_, _, b)) => settled_part(fs, *b, rest),
            _ => {}
        }
    }
}

/// So a term that is reached, and has nothing left, is the normal form that the
/// rules ask for.
pub proof fn settled_is_normal(fs: Functions, s: Term, t: Term)
    requires reaches(fs, s, t), settled(fs, t),
    ensures normal_form(fs, s, t),
{
    assert forall|u: Term| !unfolds(fs, t, u) by {
        if unfolds(fs, t, u) {
            let path = choose|path: Seq<Step>| {
                &&& #[trigger] part(t, path) is Some
                &&& unfold(fs, part(t, path).unwrap()) is Some
                &&& u == replace(t, path, unfold(fs, part(t, path).unwrap()).unwrap())
            };
            settled_part(fs, t, path);
        }
    }
}

pub proof fn settled_after_bits(fs: Functions, bits: Bits, t: Term)
    ensures settled(fs, with_bits(bits, t)) == settled(fs, t),
    decreases bits.len(),
{
    if bits.len() > 0 { settled_after_bits(fs, bits.drop_first(), t); }
}

/// Without calls, there is nothing to unfold.
pub proof fn literal_is_settled(fs: Functions, t: Term)
    requires valid_term(t, 0),
    ensures settled(fs, t),
    decreases t,
{
    if let Term::Bit(_, rest) = t { literal_is_settled(fs, *rest); }
}

/// The bits in front of a term.
pub open spec fn leading_bits(t: Term) -> Bits
    decreases t,
{
    match t {
        Term::Bit(b, rest) => seq![b] + leading_bits(*rest),
        _ => seq![],
    }
}

pub proof fn leading_bits_are(bits: Bits, t: Term)
    requires !(t is Bit),
    ensures leading_bits(with_bits(bits, t)) == bits,
    decreases bits.len(),
{
    if bits.len() > 0 { leading_bits_are(bits.drop_first(), t); }
    assert(leading_bits(with_bits(bits, t)) =~= bits);
}

/// What follows a term's leading bits can be evaluated if the term can.
pub proof fn valid_after_bits(bits: Bits, t: Term, count: nat)
    requires valid_term(with_bits(bits, t), count),
    ensures valid_term(t, count), only_v0_v1(with_bits(bits, t)) ==> only_v0_v1(t),
    decreases bits.len(),
{
    if bits.len() > 0 { valid_after_bits(bits.drop_first(), t, count); }
}

proof fn subst_only(t: Term, bindings: Bindings)
    requires
        only_v0_v1(t),
        forall|x: u32| #[trigger] bindings.dom().contains(x) ==> only_v0_v1(bindings[x]),
    ensures only_v0_v1(subst(t, bindings)),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => subst_only(*rest, bindings),
        Term::Call(_, a, b) => {
            subst_only(*a, bindings);
            subst_only(*b, bindings);
        }
        _ => {}
    }
}

proof fn part_only(t: Term, path: Seq<Step>, new: Term)
    requires only_v0_v1(t), part(t, path) is Some,
    ensures
        only_v0_v1(part(t, path).unwrap()),
        only_v0_v1(new) ==> only_v0_v1(replace(t, path, new)),
    decreases path.len(),
{
    if path.len() > 0 {
        let rest = path.drop_first();
        match (path[0], t) {
            (Step::S, Term::Bit(_, u)) => part_only(*u, rest, new),
            (Step::A, Term::Call(_, a, _)) => part_only(*a, rest, new),
            (Step::B, Term::Call(_, _, b)) => part_only(*b, rest, new),
            _ => {}
        }
    }
}

proof fn unfolds_only(fs: Functions, s: Term, t: Term, n: nat)
    requires crate::soundness::valid_functions(fs), only_v0_v1(s), unfolds_in(fs, s, t, n),
    ensures only_v0_v1(t),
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
        let new = unfold(fs, old).unwrap();
        part_only(s, path, new);
        if let Term::Call(f, a, b) = old {
            let d = fs[f as int];
            assert(valid_definition(d, f as nat));
            match *a {
                Term::Bit(bit, rest) => {
                    let body = if bit { d.step1 } else { d.step0 };
                    body_only_v0_v1(body, f as nat, true);
                    assert(only_v0_v1(*a) && only_v0_v1(*b));
                    assert(only_v0_v1(Term::Bit(bit, rest)));
                    assert(only_v0_v1(*rest));
                    subst_only(body, map![0u32 => *rest, 1u32 => *b]);
                }
                _ => {
                    body_only_v0_v1(d.base, f as nat, false);
                    subst_only(d.base, map![1u32 => *b]);
                }
            }
        }
        unfolds_only(fs, u, t, (n - 1) as nat);
    }
}

/// Unfolding brings in no new variables, or functions that there aren't.
pub proof fn reaches_good(fs: Functions, s: Term, t: Term)
    requires
        crate::soundness::valid_functions(fs), reaches(fs, s, t),
        valid_term(s, fs.len()), only_v0_v1(s),
    ensures valid_term(t, fs.len()), only_v0_v1(t),
{
    let n = choose|n: nat| unfolds_in(fs, s, t, n);
    crate::soundness::unfolds_valid(fs, s, t, n);
    unfolds_only(fs, s, t, n);
}

pub proof fn body_is_good(t: Term, n: nat, step: bool, count: nat)
    requires valid_body(t, n, step), n < count,
    ensures only_v0_v1(t), valid_term(t, count), !step ==> !has_v0(t),
{
    body_only_v0_v1(t, n, step);
    crate::soundness::valid_in_a_term(t, n, step, count);
}

/// Without v0, it doesn't matter what stands for it.
pub proof fn subst_without_v0(t: Term, a: Term, b: Term)
    requires !has_v0(t),
    ensures subst(t, map![0u32 => a, 1u32 => b]) == subst(t, map![1u32 => b]),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => subst_without_v0(*rest, a, b),
        Term::Call(_, x, y) => {
            subst_without_v0(*x, a, b);
            subst_without_v0(*y, a, b);
        }
        _ => {}
    }
}

/// A function that copies each bit gives what follows them after them.
pub proof fn copies_bits(fs: Functions, f: u32, bits: Bits, rest: Term, b: Term)
    requires
        (f as int) < fs.len(),
        crate::leap::copies_bit(f, fs[f as int].step0, false),
        crate::leap::copies_bit(f, fs[f as int].step1, true),
    ensures
        reaches(fs, Term::Call(f, Box::new(with_bits(bits, rest)), Box::new(b)),
            with_bits(bits, Term::Call(f, Box::new(rest), Box::new(b)))),
    decreases bits.len(),
{
    let end = Term::Call(f, Box::new(rest), Box::new(b));
    if bits.len() == 0 {
        reaches_itself(fs, end);
    } else {
        let more = bits.drop_first();
        let inner = with_bits(more, rest);
        let whole = Term::Call(f, Box::new(with_bits(bits, rest)), Box::new(b));
        let next = Term::Call(f, Box::new(inner), Box::new(b));
        let d = fs[f as int];
        let bindings = map![0u32 => inner, 1u32 => b];
        let copy = Term::Call(f, Box::new(Term::Var(0)), Box::new(Term::Var(1)));
        reveal_with_fuel(subst, 3);
        assert(subst(copy, bindings) == next);
        assert(unfold(fs, whole) == Some(Term::Bit(bits[0], Box::new(next))));
        reaches_body(fs, whole);
        copies_bits(fs, f, more, rest, b);
        reaches_inside(fs, Step::S, Term::Bit(bits[0], Box::new(next)), next, with_bits(more, end));
        reaches_further(fs, whole, Term::Bit(bits[0], Box::new(next)), with_bits(bits, end));
    }
}

/// What `subst` does with v0 and v1, in the shapes that leaps have.
pub proof fn leap_shapes(bits: Bits, a: Term, b: Term)
    ensures ({
        let given = map![0u32 => a, 1u32 => b];
        &&& subst(with_bits(bits, Term::Var(0)), given) == with_bits(bits, a)
        &&& subst(with_bits(bits, Term::Var(1)), given) == with_bits(bits, b)
    }),
{
    crate::proof::subst_with_bits(bits, Term::Var(0), map![0u32 => a, 1u32 => b]);
    crate::proof::subst_with_bits(bits, Term::Var(1), map![0u32 => a, 1u32 => b]);
}

pub proof fn bits_and_var_are_good(fs: Functions, bits: Bits, x: u32)
    requires x <= 1,
    ensures
        only_v0_v1(with_bits(bits, Term::Var(x))), valid_term(with_bits(bits, Term::Var(x)), fs.len()),
        settled(fs, with_bits(bits, Term::Var(x))),
    decreases bits.len(),
{
    if bits.len() > 0 { bits_and_var_are_good(fs, bits.drop_first(), x); }
}

pub proof fn closed_is_good(t: Term)
    requires crate::store::no_variables(t),
    ensures only_v0_v1(t),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => closed_is_good(*rest),
        Term::Call(_, a, b) => {
            closed_is_good(*a);
            closed_is_good(*b);
        }
        _ => {}
    }
}

// --------------------------------------------------- With more functions

/// Whether there are the same functions, and perhaps more after them.
pub open spec fn has_more(more: Functions, fs: Functions) -> bool {
    fs.len() <= more.len() && more.take(fs.len() as int) == fs
}

proof fn unfold_with_more(fs: Functions, more: Functions, t: Term)
    requires has_more(more, fs),
    ensures
        unfold(fs, t) is Some ==> unfold(more, t) == unfold(fs, t),
        valid_term(t, fs.len()) ==> unfold(more, t) == unfold(fs, t),
{
    if let Term::Call(f, _, _) = t {
        if (f as int) < fs.len() {
            assert(more.take(fs.len() as int)[f as int] == more[f as int]);
        }
    }
}

proof fn unfolds_with_more(fs: Functions, more: Functions, s: Term, t: Term, n: nat)
    requires has_more(more, fs), unfolds_in(fs, s, t, n),
    ensures unfolds_in(more, s, t, n),
    decreases n,
{
    if n > 0 {
        let u = choose|u: Term| #[trigger] unfolds(fs, s, u) && unfolds_in(fs, u, t, (n - 1) as nat);
        let path = choose|path: Seq<Step>| {
            &&& #[trigger] part(s, path) is Some
            &&& unfold(fs, part(s, path).unwrap()) is Some
            &&& u == replace(s, path, unfold(fs, part(s, path).unwrap()).unwrap())
        };
        unfold_with_more(fs, more, part(s, path).unwrap());
        assert(part(s, path) is Some);
        assert(unfolds(more, s, u));
        unfolds_with_more(fs, more, u, t, (n - 1) as nat);
    }
}

pub proof fn reaches_with_more(fs: Functions, more: Functions, s: Term, t: Term)
    requires has_more(more, fs), reaches(fs, s, t),
    ensures reaches(more, s, t),
{
    let n = choose|n: nat| unfolds_in(fs, s, t, n);
    unfolds_with_more(fs, more, s, t, n);
}

/// What only calls functions that there were still has nothing to unfold.
pub proof fn settled_with_more(fs: Functions, more: Functions, t: Term)
    requires has_more(more, fs), settled(fs, t), valid_term(t, fs.len()),
    ensures settled(more, t),
    decreases t,
{
    unfold_with_more(fs, more, t);
    match t {
        Term::Bit(_, rest) => settled_with_more(fs, more, *rest),
        Term::Call(_, a, b) => {
            settled_with_more(fs, more, *a);
            settled_with_more(fs, more, *b);
        }
        _ => {}
    }
}

pub proof fn base_as_step(t: Term, n: nat)
    requires valid_body(t, n, false),
    ensures valid_body(t, n, true),
    decreases t,
{
    match t {
        Term::Bit(_, rest) => base_as_step(*rest, n),
        Term::Call(_, a, b) => {
            base_as_step(*a, n);
            base_as_step(*b, n);
        }
        _ => {}
    }
}

} // verus!
