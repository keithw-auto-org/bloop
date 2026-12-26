//! What Verus needs to know about this crate's programs: what each one is in
//! terms of `spec/language.rs`, and facts about their encoding.

use crate::language::{
    self, Bits, encode_command, encode_eqn, encode_fact, encode_path, encode_term, index,
};
use crate::{Case, Command, Eqn, Fact, Head, Step, Tail, Term, unambiguous as unique};
use vstd::arithmetic::power2::{lemma_pow2_pos, lemma_pow2_unfold, pow2};
use crate::rules::{Bindings, matching, subst};
use crate::soundness::{extends, matching_works};
use crate::store::no_variables;
use vstd::prelude::*;

verus! {

// ------------------------------------------------ What each thing stands for

/// Some bits, and then `end`.
pub open spec fn with_bits(bits: Bits, end: language::Term) -> language::Term
    decreases bits.len(),
{
    if bits.len() == 0 {
        end
    } else {
        language::Term::Bit(bits[0], Box::new(with_bits(bits.drop_first(), end)))
    }
}

pub open spec fn term(t: Term) -> language::Term
    decreases t,
{
    with_bits(t.bits@, tail(t.tail))
}

pub open spec fn tail(t: Tail) -> language::Term
    decreases t,
{
    match t {
        Tail::E => language::Term::E,
        Tail::Var(x) => language::Term::Var(x),
        Tail::Call(f, a, b) => language::Term::Call(f, Box::new(term(*a)), Box::new(term(*b))),
    }
}

pub open spec fn case(c: Case) -> language::Case {
    match c {
        Case::E => language::Case::E,
        Case::Zero => language::Case::Zero,
        Case::One => language::Case::One,
    }
}

pub open spec fn eqn(e: Eqn) -> language::Eqn {
    match e {
        Eqn::Fn(f, c) => language::Eqn::Fn(f, case(c)),
        Eqn::Thm(n) => language::Eqn::Thm(n),
    }
}

pub open spec fn fact(f: Fact) -> language::Fact {
    match f {
        Fact::Eqn(e) => language::Fact::Eqn(eqn(e)),
        Fact::Term(t) => language::Fact::Term(term(t)),
    }
}

pub open spec fn step(s: Step) -> language::Step {
    match s {
        Step::S => language::Step::S,
        Step::A => language::Step::A,
        Step::B => language::Step::B,
    }
}

pub open spec fn path(p: Seq<Step>) -> Seq<language::Step> {
    p.map_values(|s: Step| step(s))
}

pub open spec fn how(e: Option<Eqn>) -> Option<language::Eqn> {
    match e {
        Some(e) => Some(eqn(e)),
        None => None,
    }
}

pub open spec fn command(c: Command) -> language::Command {
    match c {
        Command::Define(t) => language::Command::Define(term(t[0]), term(t[1]), term(t[2])),
        Command::Rewrite(f, p, e) => language::Command::Rewrite(fact(f), path(p@), how(e)),
        Command::Induct(f, p, t, facts) =>
            language::Command::Induct(f, term(p), term(t), fact(facts[0]), fact(facts[1]), fact(facts[2])),
        Command::Qed(e, l, r) => language::Command::Qed(eqn(e), term(l), term(r)),
    }
}

pub open spec fn program(p: Seq<Command>) -> language::Program {
    p.map_values(|c: Command| command(c))
}

// ------------------------------------------------------------------ Indices

/// The lowest w bits of n, each after a 1: an index without its end.
pub open spec fn pairs(n: nat, w: nat) -> Bits
    decreases w,
{
    if w == 0 { seq![] } else { seq![true, n % 2 == 1] + pairs(n / 2, (w - 1) as nat) }
}

/// One more bit, which is worth 2^w.
pub proof fn pairs_push(n: nat, w: nat, last: bool)
    requires n < pow2(w),
    ensures pairs((n + if last { pow2(w) } else { 0 }) as nat, w + 1) == pairs(n, w) + seq![true, last],
    decreases w,
{
    let m = (n + if last { pow2(w) } else { 0 }) as nat;
    vstd::arithmetic::power2::lemma2_to64();
    if w == 0 {
        assert(m == if last { 1nat } else { 0 });
        reveal_with_fuel(pairs, 2);
        assert(pairs(m, 1) =~= seq![true, last]);
        assert(pairs(n, w) + seq![true, last] =~= seq![true, last]);
    } else {
        let v = (w - 1) as nat;
        lemma_pow2_unfold(w);
        assert(pow2(w) == 2 * pow2(v));
        assert(m % 2 == n % 2 && m / 2 == n / 2 + if last { pow2(v) } else { 0 }) by (nonlinear_arith)
            requires m == n + (if last { pow2(w) } else { 0 }), pow2(w) == 2 * pow2(v);
        pairs_push(n / 2, v, last);
        assert(pairs(m, w + 1) =~= seq![true, m % 2 == 1] + pairs(m / 2, w));
        assert(seq![true, n % 2 == 1] + (pairs(n / 2, v) + seq![true, last])
            =~= pairs(n, w) + seq![true, last]);
    }
}

/// With its end, that is the index n, if the last bit is a 1.
pub proof fn pairs_end(n: nat, w: nat)
    requires n < pow2(w), w > 0 ==> n >= pow2((w - 1) as nat),
    ensures index(n) == pairs(n, w) + seq![false],
    decreases w,
{
    vstd::arithmetic::power2::lemma2_to64();
    if w == 0 {
        assert(index(n) =~= pairs(n, w) + seq![false]);
    } else {
        let v = (w - 1) as nat;
        lemma_pow2_unfold(w);
        if v > 0 {
            lemma_pow2_unfold(v);
        }
        pairs_end(n / 2, v);
        assert(index(n) =~= seq![true, n % 2 == 1] + index(n / 2));
        assert(index(n) =~= pairs(n, w) + seq![false]);
    }
}

/// n without its lowest w bits.
pub open spec fn high(n: nat, w: nat) -> nat
    decreases w,
{
    if w == 0 { n } else { high(n / 2, (w - 1) as nat) }
}

pub proof fn high_of_small(n: nat, w: nat)
    requires n < pow2(w),
    ensures high(n, w) == 0,
    decreases w,
{
    vstd::arithmetic::power2::lemma2_to64();
    if w > 0 {
        lemma_pow2_unfold(w);
        high_of_small(n / 2, (w - 1) as nat);
    }
}

/// If some bits start with w pairs and also with an index m, then what follows
/// the pairs starts with the rest of the index.
pub proof fn index_goes_on(m: nat, after: Bits, n: nat, w: nat, rest: Bits)
    requires index(m) + after == pairs(n, w) + rest,
    ensures
        index(high(m, w)) + after == rest,
        // If that is only its end, the last bit was a 1.
        w > 0 && rest.len() > 0 && !rest[0] && n < pow2(w) ==> n >= pow2((w - 1) as nat),
    decreases w,
{
    vstd::arithmetic::power2::lemma2_to64();
    if w == 0 {
        assert(pairs(n, w) + rest =~= rest);
    } else {
        let v = (w - 1) as nat;
        let start = seq![true, n % 2 == 1];
        assert(pairs(n, w) + rest =~= start + (pairs(n / 2, v) + rest));
        assert((index(m) + after)[0] == index(m)[0]);
        assert(m > 0);
        let there = seq![true, m % 2 == 1];
        assert(index(m) + after =~= there + (index(m / 2) + after));
        unique::same_start(there, index(m / 2) + after, start, pairs(n / 2, v) + rest);
        assert(there[1] == start[1]);
        lemma_pow2_unfold(w);
        index_goes_on(m / 2, after, n / 2, v, rest);
        if v > 0 {
            lemma_pow2_unfold(v);
        } else if rest.len() > 0 && !rest[0] {
            // The rest is the end of index(m / 2), so that is 0, and m is 1.
            assert((index(m / 2) + after)[0] == index(m / 2)[0]);
            assert(m / 2 == 0);
        }
    }
}

// ------------------------------------------------------------------- Terms

/// The bits in front of a term.
pub open spec fn literal(bits: Bits) -> Bits
    decreases bits.len(),
{
    if bits.len() == 0 {
        seq![]
    } else {
        seq![false, true, bits[0]] + literal(bits.drop_first())
    }
}

pub open spec fn encode_head(head: Head) -> Bits {
    match head {
        Head::E => seq![false, false],
        Head::Var(x) => seq![true, false] + index(x as nat),
        Head::Call(f) => seq![true, true] + index(f as nat),
    }
}

pub open spec fn encode_atom(bits: Bits, head: Head) -> Bits {
    literal(bits) + encode_head(head)
}

pub proof fn literal_push(bits: Bits, b: bool)
    ensures literal(bits.push(b)) == literal(bits) + seq![false, true, b],
    decreases bits.len(),
{
    let more = bits.push(b);
    if bits.len() == 0 {
        assert(more.drop_first() =~= seq![]);
        assert(literal(more) =~= seq![false, true, b] + literal(seq![]));
        assert(literal(more) =~= literal(bits) + seq![false, true, b]);
    } else {
        assert(more.drop_first() =~= bits.drop_first().push(b));
        literal_push(bits.drop_first(), b);
        assert(literal(more) =~= literal(bits) + seq![false, true, b]);
    }
}

pub proof fn encode_with_bits(bits: Bits, end: language::Term)
    ensures encode_term(with_bits(bits, end)) == literal(bits) + encode_term(end),
    decreases bits.len(),
{
    if bits.len() == 0 {
        assert(literal(bits) + encode_term(end) =~= encode_term(end));
    } else {
        encode_with_bits(bits.drop_first(), end);
        assert(encode_term(with_bits(bits, end)) =~= literal(bits) + encode_term(end));
    }
}

// ------------------------------------------- Terms that aren't finished yet

/// A call whose arguments aren't all there yet: its leading bits, its function,
/// and its first argument if that is.
pub type Call = (Vec<bool>, u32, Option<Box<Term>>);

pub open spec fn encode_call(call: Call) -> Bits {
    encode_atom(call.0@, Head::Call(call.1)) + match call.2 {
        Some(a) => encode_term(term(*a)),
        None => seq![],
    }
}

pub open spec fn encode_calls(calls: Seq<Call>) -> Bits
    decreases calls.len(),
{
    if calls.len() == 0 { seq![] } else { encode_calls(calls.drop_last()) + encode_call(calls.last()) }
}

pub proof fn calls_push(calls: Seq<Call>, call: Call)
    ensures encode_calls(calls.push(call)) == encode_calls(calls) + encode_call(call),
{
    assert(calls.push(call).drop_last() =~= calls);
}

pub proof fn no_calls(calls: Seq<Call>, t: language::Term)
    requires calls.len() == 0,
    ensures encode_calls(calls) + encode_term(t) == encode_term(t),
{
    assert(encode_calls(calls) + encode_term(t) =~= encode_term(t));
}

/// A term becomes the first argument of the last call.
pub proof fn first_argument(calls: Seq<Call>, bits: Vec<bool>, f: u32, t: Term)
    requires calls.len() > 0, calls.last() == (bits, f, None::<Box<Term>>),
    ensures
        encode_calls(calls.drop_last().push((bits, f, Some(Box::new(t)))))
            == encode_calls(calls) + encode_term(term(t)),
{
    let rest = calls.drop_last();
    calls_push(rest, (bits, f, Some(Box::new(t))));
    assert(encode_calls(rest) + encode_call((bits, f, Some(Box::new(t))))
        =~= encode_calls(rest) + encode_call(calls.last()) + encode_term(term(t)));
}

/// A term is the second argument of the last call, which that finishes.
pub proof fn second_argument(calls: Seq<Call>, bits: Vec<bool>, f: u32, a: Term, t: Term)
    requires calls.len() > 0, calls.last() == (bits, f, Some(Box::new(a))),
    ensures
        encode_calls(calls) + encode_term(term(t)) == encode_calls(calls.drop_last())
            + encode_term(term(Term { bits, tail: Tail::Call(f, Box::new(a), Box::new(t)) })),
{
    let whole = Tail::Call(f, Box::new(a), Box::new(t));
    encode_with_bits(bits@, tail(whole));
    let (la, lt) = (encode_term(term(a)), encode_term(term(t)));
    let head = encode_head(Head::Call(f));
    assert(encode_term(tail(whole)) =~= head + la + lt);
    assert(encode_calls(calls) + lt
        =~= encode_calls(calls.drop_last()) + (literal(bits@) + (head + la + lt)));
}

/// A term whose encoding starts with some literal bits and a call's head is that
/// call, with those bits in front.
proof fn starts_with_a_call(t: language::Term, after: Bits, bits: Bits, f: u32, rest: Bits)
    -> (r: (language::Term, language::Term))
    requires encode_term(t) + after == encode_atom(bits, Head::Call(f)) + rest,
    ensures rest == encode_term(r.0) + (encode_term(r.1) + after),
    decreases bits.len(),
{
    let whole = encode_term(t) + after;
    let head = encode_head(Head::Call(f));
    assert(whole[0] == encode_term(t)[0] && whole[1] == encode_term(t)[1]);
    if bits.len() == 0 {
        assert(encode_atom(bits, Head::Call(f)) + rest =~= head + rest);
        assert(head[0] && head[1]);
        match t {
            language::Term::Call(g, a, b) => {
                let start = seq![true, true];
                let (x, y) = (encode_term(*a) + (encode_term(*b) + after), rest);
                assert(whole =~= start + (index(g as nat) + x));
                assert(head + rest =~= start + (index(f as nat) + y));
                unique::same_start(start, index(g as nat) + x, start, index(f as nat) + y);
                unique::index_unique(g as nat, f as nat, x, y);
                (*a, *b)
            }
            _ => (t, t),
        }
    } else {
        let there = seq![false, true, bits[0]];
        let more = encode_atom(bits.drop_first(), Head::Call(f)) + rest;
        assert(encode_atom(bits, Head::Call(f)) + rest =~= there + more);
        match t {
            language::Term::Bit(b, u) => {
                let start = seq![false, true, b];
                assert(whole =~= start + (encode_term(*u) + after));
                unique::same_start(start, encode_term(*u) + after, there, more);
                starts_with_a_call(*u, after, bits.drop_first(), f, rest)
            }
            _ => (t, t),
        }
    }
}

proof fn calls_first(calls: Seq<Call>)
    requires calls.len() > 0,
    ensures encode_calls(calls) == encode_call(calls[0]) + encode_calls(calls.drop_first()),
    decreases calls.len(),
{
    let (first, rest) = (calls[0], calls.drop_first());
    if calls.len() == 1 {
        assert(calls.drop_last() =~= seq![]);
        assert(rest =~= seq![]);
        assert(encode_calls(calls) =~= encode_call(first) + encode_calls(rest));
    } else {
        calls_first(calls.drop_last());
        assert(calls.drop_last().drop_first() =~= rest.drop_last());
        assert(encode_calls(calls) =~= encode_call(first) + encode_calls(rest));
    }
}

/// If a term, and then some bits, are some unfinished calls and then `rest`,
/// then `rest` starts with a term.
pub proof fn calls_need_a_term(calls: Seq<Call>, t: language::Term, after: Bits, rest: Bits)
    -> (r: (language::Term, Bits))
    requires encode_term(t) + after == encode_calls(calls) + rest,
    ensures rest == encode_term(r.0) + r.1,
    decreases calls.len(),
{
    if calls.len() == 0 {
        assert(encode_calls(calls) + rest =~= rest);
        (t, after)
    } else {
        calls_first(calls);
        let (bits, f, first) = calls[0];
        let others = encode_calls(calls.drop_first()) + rest;
        match first {
            None => {
                assert(encode_calls(calls) + rest =~= encode_atom(bits@, Head::Call(f)) + others);
                let (a, b) = starts_with_a_call(t, after, bits@, f, others);
                calls_need_a_term(calls.drop_first(), a, encode_term(b) + after, rest)
            }
            Some(a0) => {
                let after_a = encode_term(term(*a0)) + others;
                assert(encode_calls(calls) + rest =~= encode_atom(bits@, Head::Call(f)) + after_a);
                let (a, b) = starts_with_a_call(t, after, bits@, f, after_a);
                unique::term_unique(a, term(*a0), encode_term(b) + after, others);
                calls_need_a_term(calls.drop_first(), b, after, rest)
            }
        }
    }
}

/// Every term's encoding starts with an atom.
pub proof fn starts_with_an_atom(t: language::Term, after: Bits) -> (r: (Bits, Head, Bits))
    ensures encode_term(t) + after == encode_atom(r.0, r.1) + r.2,
    decreases t,
{
    let none: Bits = seq![];
    match t {
        language::Term::E => {
            assert(encode_term(t) + after =~= encode_atom(none, Head::E) + after);
            (none, Head::E, after)
        }
        language::Term::Var(x) => {
            assert(encode_term(t) + after =~= encode_atom(none, Head::Var(x)) + after);
            (none, Head::Var(x), after)
        }
        language::Term::Call(f, a, b) => {
            let rest = encode_term(*a) + encode_term(*b) + after;
            assert(encode_term(t) + after =~= encode_atom(none, Head::Call(f)) + rest);
            (none, Head::Call(f), rest)
        }
        language::Term::Bit(b, u) => {
            let (bits, head, rest) = starts_with_an_atom(*u, after);
            let more = seq![b] + bits;
            assert(more.drop_first() =~= bits);
            assert(encode_term(t) + after =~= seq![false, true, b] + (encode_term(*u) + after));
            assert(encode_atom(more, head) + rest =~= seq![false, true, b] + (encode_atom(bits, head) + rest));
            (more, head, rest)
        }
    }
}

/// An atom that starts with some literal bits goes on after them.
pub proof fn atom_goes_on(b: Bits, h: Head, after: Bits, bits: Bits, rest: Bits)
    requires encode_atom(b, h) + after == literal(bits) + rest,
    ensures b.len() >= bits.len(), rest == encode_atom(b.skip(bits.len() as int), h) + after,
    decreases bits.len(),
{
    let whole = encode_atom(b, h) + after;
    if bits.len() == 0 {
        assert(literal(bits) + rest =~= rest);
        assert(b.skip(0) =~= b);
    } else {
        let there = seq![false, true, bits[0]];
        let more = literal(bits.drop_first()) + rest;
        assert(literal(bits) + rest =~= there + more);
        if b.len() == 0 {
            assert(whole =~= encode_head(h) + after);
            assert(whole[0] == encode_head(h)[0] && whole[1] == encode_head(h)[1]);
        } else {
            let start = seq![false, true, b[0]];
            assert(whole =~= start + (encode_atom(b.drop_first(), h) + after));
            unique::same_start(start, encode_atom(b.drop_first(), h) + after, there, more);
            atom_goes_on(b.drop_first(), h, after, bits.drop_first(), rest);
            assert(b.drop_first().skip(bits.len() - 1) =~= b.skip(bits.len() as int));
        }
    }
}

/// What an atom's first bits are.
pub proof fn atoms_start(rest: Bits)
    ensures forall|b: Bits, h: Head, after: Bits| rest == #[trigger] (encode_atom(b, h) + after)
        ==> rest.len() >= 2 && if b.len() == 0 {
            rest == encode_head(h) + after
        } else {
            rest.len() >= 3 && !rest[0] && rest[1]
        },
{
    assert forall|b: Bits, h: Head, after: Bits| rest == #[trigger] (encode_atom(b, h) + after)
        implies rest.len() >= 2 && if b.len() == 0 {
            rest == encode_head(h) + after
        } else {
            rest.len() >= 3 && !rest[0] && rest[1]
        } by {
        if b.len() == 0 {
            assert(encode_atom(b, h) + after =~= encode_head(h) + after);
        } else {
            assert(encode_atom(b, h) + after =~= seq![false, true, b[0]]
                + (literal(b.drop_first()) + encode_head(h) + after));
        }
    }
}

/// If a head is for a variable or a call, its index is in what is left.
pub proof fn heads_have_an_index(rest: Bits, call: bool, left: Bits)
    requires rest == seq![true, call] + left,
    ensures forall|h: Head, after: Bits| rest == #[trigger] (encode_head(h) + after)
        ==> exists|n: u32| left == #[trigger] (index(n as nat) + after),
{
    assert forall|h: Head, after: Bits| rest == #[trigger] (encode_head(h) + after)
        implies exists|n: u32| left == #[trigger] (index(n as nat) + after) by {
        assert((encode_head(h) + after)[0] == encode_head(h)[0]);
        match h {
            Head::E => {}
            Head::Var(n) => {
                assert(encode_head(h) + after =~= seq![true, false] + (index(n as nat) + after));
                unique::same_start(seq![true, false], index(n as nat) + after, seq![true, call], left);
            }
            Head::Call(n) => {
                assert(encode_head(h) + after =~= seq![true, true] + (index(n as nat) + after));
                unique::same_start(seq![true, true], index(n as nat) + after, seq![true, call], left);
            }
        }
    }
}

// ---------------------------------------------------- Equations and facts

/// What is left after an equation's first bit.
pub proof fn eqn_goes_on(start: Bits, theorem: bool, left: Bits)
    requires start == seq![theorem] + left,
    ensures forall|e: language::Eqn, after: Bits| start == #[trigger] (encode_eqn(e) + after)
        ==> match e {
            language::Eqn::Fn(f, c) => !theorem
                && left == index(f as nat) + (unique::encode_case(c) + after),
            language::Eqn::Thm(n) => theorem && left == index(n as nat) + after,
        },
{
    assert forall|e: language::Eqn, after: Bits| start == #[trigger] (encode_eqn(e) + after)
        implies match e {
            language::Eqn::Fn(f, c) => !theorem
                && left == index(f as nat) + (unique::encode_case(c) + after),
            language::Eqn::Thm(n) => theorem && left == index(n as nat) + after,
        } by {
        let (b, more) = match e {
            language::Eqn::Fn(f, c) => (false, index(f as nat) + (unique::encode_case(c) + after)),
            language::Eqn::Thm(n) => (true, index(n as nat) + after),
        };
        assert(encode_eqn(e) + after =~= seq![b] + more);
        unique::same_start(seq![b], more, seq![theorem], left);
        assert(seq![b][0] == seq![theorem][0]);
    }
}

/// After a function's number, an equation still has its case.
pub proof fn eqn_has_a_case(start: Bits, left: Bits, n: u32, rest: Bits)
    requires start == seq![false] + left, left == index(n as nat) + rest,
    ensures forall|e: language::Eqn, after: Bits| start == #[trigger] (encode_eqn(e) + after)
        ==> rest.len() > 0 && (rest[0] ==> rest.len() > 1),
{
    eqn_goes_on(start, false, left);
    assert forall|e: language::Eqn, after: Bits| start == #[trigger] (encode_eqn(e) + after)
        implies rest.len() > 0 && (rest[0] ==> rest.len() > 1) by {
        if let language::Eqn::Fn(f, c) = e {
            let case = unique::encode_case(c);
            unique::index_unique(f as nat, n as nat, case + after, rest);
            assert(rest[0] == case[0]);
        }
    }
}

/// What is left after a fact's first bit.
pub proof fn fact_goes_on(start: Bits, named: bool, left: Bits)
    requires start == seq![named] + left,
    ensures forall|f: language::Fact, after: Bits| start == #[trigger] (encode_fact(f) + after)
        ==> match f {
            language::Fact::Eqn(e) => named && left == encode_eqn(e) + after,
            language::Fact::Term(t) => !named && left == encode_term(t) + after,
        },
{
    assert forall|f: language::Fact, after: Bits| start == #[trigger] (encode_fact(f) + after)
        implies match f {
            language::Fact::Eqn(e) => named && left == encode_eqn(e) + after,
            language::Fact::Term(t) => !named && left == encode_term(t) + after,
        } by {
        let (b, more) = match f {
            language::Fact::Eqn(e) => (true, encode_eqn(e) + after),
            language::Fact::Term(t) => (false, encode_term(t) + after),
        };
        assert(encode_fact(f) + after =~= seq![b] + more);
        unique::same_start(seq![b], more, seq![named], left);
        assert(seq![b][0] == seq![named][0]);
    }
}

/// What is left after the first bit of what a rewrite is by.
pub proof fn how_goes_on(start: Bits, normalize: bool, left: Bits)
    requires start == seq![normalize] + left,
    ensures forall|e: Option<language::Eqn>, after: Bits| start == #[trigger] (unique::encode_how(e) + after)
        ==> match e {
            Some(e) => !normalize && left == encode_eqn(e) + after,
            None => normalize,
        },
{
    assert forall|e: Option<language::Eqn>, after: Bits| start == #[trigger] (unique::encode_how(e) + after)
        implies match e {
            Some(e) => !normalize && left == encode_eqn(e) + after,
            None => normalize,
        } by {
        let (b, more) = match e {
            Some(e) => (false, encode_eqn(e) + after),
            None => (true, after),
        };
        assert(unique::encode_how(e) + after =~= seq![b] + more);
        unique::same_start(seq![b], more, seq![normalize], left);
        assert(seq![b][0] == seq![normalize][0]);
    }
}

// ------------------------------------------------------------------- Paths

/// A path without its end.
pub open spec fn letters(p: Seq<language::Step>) -> Bits
    decreases p.len(),
{
    if p.len() == 0 { seq![] } else { unique::encode_step(p[0]) + letters(p.drop_first()) }
}

pub proof fn letters_push(p: Seq<language::Step>, s: language::Step)
    ensures letters(p.push(s)) == letters(p) + unique::encode_step(s),
    decreases p.len(),
{
    let more = p.push(s);
    if p.len() == 0 {
        assert(more.drop_first() =~= seq![]);
        assert(letters(more) =~= unique::encode_step(s) + letters(seq![]));
        assert(letters(more) =~= letters(p) + unique::encode_step(s));
    } else {
        assert(more.drop_first() =~= p.drop_first().push(s));
        letters_push(p.drop_first(), s);
        assert(letters(more) =~= letters(p) + unique::encode_step(s));
    }
}

pub proof fn letters_end(p: Seq<language::Step>)
    ensures encode_path(p) == letters(p) + seq![false, false],
    decreases p.len(),
{
    if p.len() > 0 {
        letters_end(p.drop_first());
    }
    assert(encode_path(p) =~= letters(p) + seq![false, false]);
}

/// A path that starts with some letters goes on after them.
pub proof fn path_goes_on(p: Seq<language::Step>, after: Bits, read: Seq<language::Step>, rest: Bits)
    requires encode_path(p) + after == letters(read) + rest,
    ensures p.len() >= read.len(), rest == encode_path(p.skip(read.len() as int)) + after,
    decreases read.len(),
{
    let whole = encode_path(p) + after;
    if read.len() == 0 {
        assert(letters(read) + rest =~= rest);
        assert(p.skip(0) =~= p);
    } else {
        let there = unique::encode_step(read[0]);
        let more = letters(read.drop_first()) + rest;
        assert(letters(read) + rest =~= there + more);
        assert(whole[0] == encode_path(p)[0] && whole[1] == encode_path(p)[1]);
        if p.len() > 0 {
            let start = unique::encode_step(p[0]);
            assert(whole =~= start + (encode_path(p.drop_first()) + after));
            unique::same_start(start, encode_path(p.drop_first()) + after, there, more);
            path_goes_on(p.drop_first(), after, read.drop_first(), rest);
            assert(p.drop_first().skip(read.len() - 1) =~= p.skip(read.len() as int));
        }
    }
}

// --------------------------------------------------------------- Commands

/// A part of a command.
pub enum Part {
    Term(language::Term),
    Fact(language::Fact),
    Eqn(language::Eqn),
    Index(u32),
    Path(Seq<language::Step>),
    How(Option<language::Eqn>),
}

pub open spec fn encode_part(part: Part) -> Bits {
    match part {
        Part::Term(t) => encode_term(t),
        Part::Fact(f) => encode_fact(f),
        Part::Eqn(e) => encode_eqn(e),
        Part::Index(n) => index(n as nat),
        Part::Path(p) => encode_path(p),
        Part::How(e) => unique::encode_how(e),
    }
}

/// The two bits that say which command it is.
pub open spec fn kind(c: language::Command) -> (bool, bool) {
    match c {
        language::Command::Define(..) => (false, false),
        language::Command::Rewrite(..) => (false, true),
        language::Command::Induct(..) => (true, false),
        language::Command::Qed(..) => (true, true),
    }
}

pub open spec fn parts(c: language::Command) -> Seq<Part> {
    match c {
        language::Command::Define(a, b, c) => seq![Part::Term(a), Part::Term(b), Part::Term(c)],
        language::Command::Rewrite(f, p, e) => seq![Part::Fact(f), Part::Path(p), Part::How(e)],
        language::Command::Induct(f, p, t, a, b, c) => seq![
            Part::Index(f), Part::Term(p), Part::Term(t), Part::Fact(a), Part::Fact(b), Part::Fact(c),
        ],
        language::Command::Qed(e, l, r) => seq![Part::Eqn(e), Part::Term(l), Part::Term(r)],
    }
}

/// Some parts, and then `after`.
pub open spec fn encode_parts(parts: Seq<Part>, after: Bits) -> Bits
    decreases parts.len(),
{
    if parts.len() == 0 { after } else { encode_part(parts[0]) + encode_parts(parts.drop_first(), after) }
}

/// A command's encoding is its kind, and then its parts.
pub proof fn all_parts(c: language::Command, after: Bits)
    ensures
        encode_command(c) + after == seq![kind(c).0, kind(c).1] + encode_parts(parts(c), after),
{
    let ps = parts(c);
    reveal_with_fuel(encode_parts, 7);
    let two = seq![kind(c).0, kind(c).1];
    if let language::Command::Induct(f, p, t, a, b, d) = c {
        unique::regroup7(two, index(f as nat), encode_term(p), encode_term(t), encode_fact(a),
            encode_fact(b), encode_fact(d), after);
        assert(ps.drop_first().drop_first().drop_first().drop_first().drop_first().drop_first() =~= seq![]);
    } else {
        unique::regroup4(two, encode_part(ps[0]), encode_part(ps[1]), encode_part(ps[2]), after);
        assert(ps.drop_first().drop_first().drop_first() =~= seq![]);
    }
}

/// The rules never accept an empty path, and the decoder rejects it.
pub open spec fn has_path(c: language::Command) -> bool {
    c matches language::Command::Rewrite(_, p, _) ==> p.len() > 0
}

pub open spec fn has_paths(p: language::Program) -> bool {
    forall|i: int| 0 <= i < p.len() ==> has_path(#[trigger] p[i])
}

pub open spec fn starts_with_a_command(bits: Bits) -> bool {
    exists|c: language::Command, after: Bits| has_path(c) && bits == #[trigger] (encode_command(c) + after)
}

/// Whether any command that `start` starts with is of this kind, and after its
/// first i parts, goes on with what is left.
pub open spec fn in_step(start: Bits, k: (bool, bool), i: int, left: Bits) -> bool {
    forall|c: language::Command, after: Bits|
        has_path(c) && start == #[trigger] (encode_command(c) + after) ==> {
            &&& kind(c) == k
            &&& left == encode_parts(parts(c).skip(i), after)
            // So the next part is there.
            &&& i < parts(c).len()
                ==> left == encode_part(parts(c)[i]) + encode_parts(parts(c).skip(i + 1), after)
        }
}

proof fn unroll(ps: Seq<Part>, i: int, after: Bits)
    requires 0 <= i < ps.len(),
    ensures encode_parts(ps.skip(i), after) == encode_part(ps[i]) + encode_parts(ps.skip(i + 1), after),
{
    assert(ps.skip(i).drop_first() =~= ps.skip(i + 1));
}

/// After the first two bits, all the parts are left.
pub proof fn first_part(start: Bits, k: (bool, bool), left: Bits)
    requires start == seq![k.0, k.1] + left,
    ensures in_step(start, k, 0, left),
{
    assert forall|c: language::Command, after: Bits|
        has_path(c) && start == #[trigger] (encode_command(c) + after) implies {
            &&& kind(c) == k
            &&& left == encode_parts(parts(c).skip(0), after)
            &&& 0 < parts(c).len()
                ==> left == encode_part(parts(c)[0]) + encode_parts(parts(c).skip(1), after)
        } by {
        let (a, b) = (seq![kind(c).0, kind(c).1], seq![k.0, k.1]);
        all_parts(c, after);
        unique::same_start(a, encode_parts(parts(c), after), b, left);
        assert(a[0] == b[0] && a[1] == b[1]);
        assert(parts(c).skip(0) =~= parts(c));
        unroll(parts(c), 0, after);
    }
}

/// Which form a part has.
pub open spec fn form(part: Part) -> nat {
    match part {
        Part::Term(_) => 0,
        Part::Fact(_) => 1,
        Part::Eqn(_) => 2,
        Part::Index(_) => 3,
        Part::Path(_) => 4,
        Part::How(_) => 5,
    }
}

/// The form of each part, for each kind of command.
pub open spec fn forms(k: (bool, bool)) -> Seq<nat> {
    match k {
        (false, false) => seq![0, 0, 0],
        (false, true) => seq![1, 4, 5],
        (true, false) => seq![3, 0, 0, 1, 1, 1],
        (true, true) => seq![2, 0, 0],
    }
}

proof fn part_unique(a: Part, b: Part, x: Bits, y: Bits)
    requires encode_part(a) + x == encode_part(b) + y, form(a) == form(b),
    ensures a == b, x == y,
{
    match (a, b) {
        (Part::Term(a), Part::Term(b)) => unique::term_unique(a, b, x, y),
        (Part::Fact(a), Part::Fact(b)) => unique::fact_unique(a, b, x, y),
        (Part::Eqn(a), Part::Eqn(b)) => unique::eqn_unique(a, b, x, y),
        (Part::Index(a), Part::Index(b)) => unique::index_unique(a as nat, b as nat, x, y),
        (Part::Path(a), Part::Path(b)) => unique::path_unique(a, b, x, y),
        (Part::How(a), Part::How(b)) => unique::how_unique(a, b, x, y),
        _ => {}
    }
}

/// One more part has been read.
pub proof fn next_part(start: Bits, k: (bool, bool), i: int, part: Part, before: Bits, left: Bits)
    requires
        in_step(start, k, i, before),
        before == encode_part(part) + left,
        0 <= i < forms(k).len(),
        form(part) == forms(k)[i],
    ensures in_step(start, k, i + 1, left),
{
    assert forall|c: language::Command, after: Bits|
        has_path(c) && start == #[trigger] (encode_command(c) + after) implies {
            &&& kind(c) == k
            &&& left == encode_parts(parts(c).skip(i + 1), after)
            &&& i + 1 < parts(c).len()
                ==> left == encode_part(parts(c)[i + 1]) + encode_parts(parts(c).skip(i + 2), after)
        } by {
        let ps = parts(c);
        assert(ps.len() == forms(k).len() && form(ps[i]) == forms(k)[i]);
        part_unique(ps[i], part, encode_parts(ps.skip(i + 1), after), left);
        if i + 1 < ps.len() {
            unroll(ps, i + 1, after);
        }
    }
}

/// How the parts of a command, one after another, make up its encoding.
pub proof fn whole_command(c: language::Command, after: Bits)
    ensures ({
        let ps = parts(c);
        let two = seq![kind(c).0, kind(c).1];
        let last = |i: int| encode_part(ps[i]) + after;
        encode_command(c) + after == two + if ps.len() == 3 {
            encode_part(ps[0]) + (encode_part(ps[1]) + last(2))
        } else {
            encode_part(ps[0]) + (encode_part(ps[1]) + (encode_part(ps[2]) + (encode_part(ps[3])
                + (encode_part(ps[4]) + last(5)))))
        }
    }),
{
    let ps = parts(c);
    all_parts(c, after);
    assert(ps.skip(0) =~= ps);
    unroll(ps, 0, after);
    unroll(ps, 1, after);
    unroll(ps, 2, after);
    if ps.len() == 6 {
        unroll(ps, 3, after);
        unroll(ps, 4, after);
        unroll(ps, 5, after);
        assert(ps.skip(6) =~= seq![]);
    } else {
        assert(ps.skip(3) =~= seq![]);
    }
}

/// Everything takes some bits.
pub proof fn nothing_is_empty(start: Bits)
    ensures
        start.len() == 0 ==> {
            &&& forall|f: language::Fact, after: Bits| start != #[trigger] (encode_fact(f) + after)
            &&& forall|e: language::Eqn, after: Bits| start != #[trigger] (encode_eqn(e) + after)
            &&& forall|e: Option<language::Eqn>, after: Bits|
                start != #[trigger] (unique::encode_how(e) + after)
        },
        start.len() < 2 ==> {
            &&& forall|p: Seq<language::Step>, after: Bits| start != #[trigger] (encode_path(p) + after)
            &&& forall|c: language::Command, after: Bits| start != #[trigger] (encode_command(c) + after)
        },
{
}

// --------------------------------------------------------------- Programs

pub proof fn encode_push(p: language::Program, c: language::Command)
    ensures language::encode(p.push(c)) == language::encode(p) + encode_command(c),
    decreases p.len(),
{
    let more = p.push(c);
    if p.len() == 0 {
        assert(more.drop_first() =~= seq![]);
        assert(language::encode(more) =~= encode_command(c) + language::encode(seq![]));
        assert(language::encode(more) =~= language::encode(p) + encode_command(c));
    } else {
        assert(more.drop_first() =~= p.drop_first().push(c));
        encode_push(p.drop_first(), c);
        assert(language::encode(more) =~= language::encode(p) + encode_command(c));
    }
}

/// If what is left after some commands doesn't start with another, then no
/// program is all of the bits.
pub proof fn no_command_no_program(read: language::Program, rest: Bits)
    requires rest.len() > 0,
    ensures
        !starts_with_a_command(rest) ==> forall|p: language::Program|
            #[trigger] language::encode(p) == language::encode(read) + rest ==> !has_paths(p),
{
    assert forall|p: language::Program|
        #[trigger] language::encode(p) == language::encode(read) + rest && has_paths(p)
        implies starts_with_a_command(rest) by {
        program_goes_on(p, read, rest);
    }
}

proof fn program_goes_on(p: language::Program, read: language::Program, rest: Bits)
    requires
        language::encode(p) == language::encode(read) + rest,
        rest.len() > 0,
        has_paths(p),
    ensures starts_with_a_command(rest),
    decreases read.len(),
{
    let all = language::encode(p);
    assert(p.len() > 0);
    let (c, more) = (p[0], p.drop_first());
    if read.len() == 0 {
        assert(language::encode(read) + rest =~= rest);
        assert(rest == encode_command(c) + language::encode(more));
    } else {
        let others = language::encode(read.drop_first()) + rest;
        assert(language::encode(read) + rest =~= encode_command(read[0]) + others);
        unique::command_unique(c, read[0], language::encode(more), others);
        assert forall|i: int| 0 <= i < more.len() implies has_path(#[trigger] more[i]) by {
            assert(more[i] == p[i + 1]);
        }
        program_goes_on(more, read.drop_first(), rest);
    }
}

// --------------------------------------------- Matching and substitution

/// A term's size, counting every bit, variable and call.
pub open spec fn size(t: language::Term) -> nat
    decreases t,
{
    match t {
        language::Term::E | language::Term::Var(_) => 1,
        language::Term::Bit(_, rest) => 1 + size(*rest),
        language::Term::Call(_, a, b) => 1 + size(*a) + size(*b),
    }
}

pub proof fn size_with_bits(bits: Bits, end: language::Term)
    ensures size(with_bits(bits, end)) == bits.len() + size(end),
    decreases bits.len(),
{
    if bits.len() > 0 { size_with_bits(bits.drop_first(), end); }
}

/// A term has only one way to be some bits and then something else.
pub proof fn same_lead(a: Bits, b: Bits, s: language::Term, t: language::Term)
    requires with_bits(a, s) == with_bits(b, t), !(s is Bit), !(t is Bit),
    ensures a == b, s == t,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        same_lead(a.drop_first(), b.drop_first(), s, t);
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

pub proof fn subst_with_bits(bits: Bits, end: language::Term, bindings: Bindings)
    ensures subst(with_bits(bits, end), bindings) == with_bits(bits, subst(end, bindings)),
    decreases bits.len(),
{
    if bits.len() > 0 { subst_with_bits(bits.drop_first(), end, bindings); }
}

pub proof fn subst_closed(t: language::Term, bindings: Bindings)
    requires no_variables(t),
    ensures subst(t, bindings) == t,
    decreases t,
{
    match t {
        language::Term::Bit(_, rest) => subst_closed(*rest, bindings),
        language::Term::Call(_, a, b) => {
            subst_closed(*a, bindings);
            subst_closed(*b, bindings);
        }
        _ => {}
    }
}

/// A term without variables matches itself.
pub proof fn matches_itself(t: language::Term, bindings: Bindings)
    requires no_variables(t),
    ensures matching(t, t, bindings) == Some(bindings),
    decreases t,
{
    match t {
        language::Term::Bit(_, rest) => matches_itself(*rest, bindings),
        language::Term::Call(_, a, b) => {
            matches_itself(*a, bindings);
            matches_itself(*b, bindings);
        }
        _ => {}
    }
}

/// With the bindings that a match gives, or more, it matches without any new ones.
pub proof fn matches_with_more(p: language::Term, t: language::Term, some: Bindings, more: Bindings)
    requires
        matching(p, t, some) is Some,
        extends(more, matching(p, t, some).unwrap()),
    ensures matching(p, t, more) == Some(more),
    decreases p,
{
    match (p, t) {
        (language::Term::Var(n), _) => {
            assert(matching(p, t, some).unwrap().dom().contains(n));
        }
        (language::Term::Bit(_, p), language::Term::Bit(_, u)) => matches_with_more(*p, *u, some, more),
        (language::Term::Call(_, p, q), language::Term::Call(_, u, v)) => {
            let first = matching(*p, *u, some).unwrap();
            matching_works(*q, *v, first);
            let second = matching(*q, *v, first).unwrap();
            assert(extends(more, first)) by {
                assert forall|n: u32| #[trigger] first.dom().contains(n)
                    implies more.dom().contains(n) && more[n] == first[n] by {
                    assert(second.dom().contains(n));
                }
            }
            matches_with_more(*p, *u, some, more);
            matches_with_more(*q, *v, first, more);
        }
        _ => {}
    }
}

pub proof fn still_matches(p: language::Term, t: language::Term, some: Bindings, more: Bindings)
    requires matching(p, t, some) == Some(some), extends(more, some),
    ensures matching(p, t, more) == Some(more),
{
    matches_with_more(p, t, some, more);
}

pub proof fn matches_again(p: language::Term, t: language::Term, some: Bindings)
    ensures matching(p, t, some) matches Some(more) ==> matching(p, t, more) == Some(more),
{
    if let Some(more) = matching(p, t, some) {
        assert(extends(more, more));
        matches_with_more(p, t, some, more);
    }
}

/// The bits in some bytes, and then those in more.
pub proof fn bits_in_two(a: Seq<u8>, b: Seq<u8>)
    ensures language::bits_in(a + b) == language::bits_in(a) + language::bits_in(b),
{
    let n = 8 * a.len();
    assert forall|i: int| n <= i < n + 8 * b.len() implies
        (a + b)[i / 8] == #[trigger] b[(i - n) / 8] && i % 8 == (i - n) % 8 by {}
    assert(language::bits_in(a + b) =~= language::bits_in(a) + language::bits_in(b));
}

/// The encoding of two programs together is that of one, and then the other.
pub proof fn encode_in_two(p: language::Program, q: language::Program)
    ensures language::encode(p + q) == language::encode(p) + language::encode(q),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + q =~= q);
        assert(language::encode(p) + language::encode(q) =~= language::encode(q));
    } else {
        encode_in_two(p.drop_first(), q);
        assert((p + q).drop_first() =~= p.drop_first() + q);
        assert(language::encode(p + q) =~= language::encode(p) + language::encode(q));
    }
}

} // verus!
