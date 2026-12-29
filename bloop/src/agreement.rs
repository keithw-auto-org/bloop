//! Proves that `WELL_FORMED`, which is written in Bloop, and the decoder, which is
//! written in Rust, agree about what a Bloop program is.
//!
//! For a stack of what still has to come, `follows` says which strings can. Reading a bit
//! and putting something else on the stack fits that, for every row of the grammar. So
//! `FROM` says yes exactly to the strings that can follow a stack, and `WELL_FORMED` to
//! the encodings of programs.

use crate::grammar::*;
use crate::language::*;
use crate::language::call;
use crate::proof::{has_path, has_paths, with_bits};
use crate::unambiguous::{self as unique, encode_case, encode_how};
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// Whether some functions start with Bloop's.
pub open spec fn on_bloop(fs: Functions) -> bool {
    crate::unfolding::has_more(fs, bloop_functions())
}

// ------------------------------------------------- What the helpers compute

proof fn defined(fs: Functions, n: u32)
    requires on_bloop(fs), n <= WELL_FORMED,
    ensures n < fs.len(), fs[n as int] == definition(n),
{
    assert(fs.take(bloop_functions().len() as int)[n as int] == fs[n as int]);
}

proof fn body_bits(fs: Functions, f: nat, x: Bits, p: Bits, bits: Bits, t: Term)
    ensures body(fs, f, x, p, with_bits(bits, t)) == bits + body(fs, f, x, p, t),
    decreases bits.len(),
{
    if bits.len() == 0 {
        assert(bits + body(fs, f, x, p, t) =~= body(fs, f, x, p, t));
    } else {
        body_bits(fs, f, x, p, bits.drop_first(), t);
        assert(body(fs, f, x, p, with_bits(bits, t)) =~= bits + body(fs, f, x, p, t));
    }
}

/// The value of a call of a function before `f`, and of one of `f` itself, in its body.
proof fn body_calls(fs: Functions, f: nat, x: Bits, p: Bits)
    ensures
        forall|g: u32, t: Term| g < f ==> #[trigger] body(fs, f, x, p, one(g, t))
            == call(fs, g as nat, body(fs, f, x, p, t), seq![]),
        forall|g: u32, s: Term, t: Term| g < f ==> #[trigger] body(fs, f, x, p, two(g, s, t))
            == call(fs, g as nat, body(fs, f, x, p, s), body(fs, f, x, p, t)),
        forall|g: u32, s: Term, t: Term| g == f && x.len() > 0
            ==> #[trigger] body(fs, f, x, p, two(g, s, t))
                == call(fs, f, x.drop_first(), body(fs, f, x, p, t)),
        forall|g: u32, t: Term| g == f && x.len() > 0
            ==> #[trigger] body(fs, f, x, p, one(g, t)) == call(fs, f, x.drop_first(), seq![]),
        x.len() > 0 ==> body(fs, f, x, p, v0()) == x.drop_first(),
        body(fs, f, x, p, v1()) == p,
        body(fs, f, x, p, Term::E) == Seq::<bool>::empty(),
{
    reveal_with_fuel(body, 2);
}

pub proof fn same_is(fs: Functions, x: Bits)
    requires on_bloop(fs),
    ensures call(fs, SAME as nat, x, seq![]) == x,
{
    defined(fs, SAME);
    let (f, e): (nat, Bits) = (SAME as nat, seq![]);
    body_calls(fs, f, x, e);
    if x.len() > 0 {
        assert(body(fs, f, x, e, bit(x[0], v0())) == seq![x[0]] + body(fs, f, x, e, v0()));
        assert(call(fs, f, x, e) == body(fs, f, x, e, bit(x[0], v0())));
        assert(seq![x[0]] + x.drop_first() =~= x);
    } else {
        assert(call(fs, f, x, e) =~= x);
    }
}

pub proof fn and_is(fs: Functions, x: Bits, y: Bits)
    requires on_bloop(fs),
    ensures call(fs, AND as nat, x, y) == if x.len() == 0 { seq![] } else { y },
{
    defined(fs, AND);
}

proof fn not_is(fs: Functions, x: Bits)
    requires on_bloop(fs),
    ensures call(fs, NOT as nat, x, seq![]) == if x.len() == 0 { seq![true] } else { seq![] },
{
    defined(fs, NOT);
    let (f, e): (nat, Bits) = (NOT as nat, seq![]);
    body_calls(fs, f, x, e);
    assert(body(fs, f, x, e, bit(true, Term::E)) == seq![true] + body(fs, f, x, e, Term::E));
    assert(seq![true] + Seq::<bool>::empty() =~= seq![true]);
    if x.len() == 0 {
        assert(call(fs, f, x, e) == body(fs, f, x, e, bit(true, Term::E)));
    } else {
        assert(call(fs, f, x, e) == body(fs, f, x, e, Term::E));
    }
}

proof fn append_is(fs: Functions, x: Bits, y: Bits)
    requires on_bloop(fs),
    ensures call(fs, APPEND as nat, x, y) == x + y,
    decreases x.len(),
{
    defined(fs, APPEND);
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        append_is(fs, x.drop_first(), y);
        let rest = two(APPEND, v0(), v1());
        assert(body(fs, APPEND as nat, x, y, v1()) == y);
        assert(body(fs, APPEND as nat, x, y, rest) == call(fs, APPEND as nat, x.drop_first(), y));
        assert(body(fs, APPEND as nat, x, y, bit(x[0], rest))
            == seq![x[0]] + call(fs, APPEND as nat, x.drop_first(), y));
        assert(x + y =~= seq![x[0]] + (x.drop_first() + y));
    }
}

/// What is left of p after dropping as many bits as x has.
proof fn drop_is(fs: Functions, x: Bits, p: Bits)
    requires on_bloop(fs),
    ensures call(fs, DROP as nat, x, p).len() == if p.len() > x.len() { p.len() - x.len() } else { 0 },
    decreases x.len(),
{
    defined(fs, DROP);
    defined(fs, TAIL);
    if x.len() > 0 {
        let shorter = call(fs, TAIL as nat, p, seq![]);
        body_calls(fs, DROP as nat, x, p);
        assert(shorter.len() == if p.len() > 0 { p.len() - 1 } else { 0 });
        drop_is(fs, x.drop_first(), shorter);
        let rest = two(DROP, v0(), one(TAIL, v1()));
        assert(body(fs, DROP as nat, x, p, v1()) == p);
        assert(body(fs, DROP as nat, x, p, one(TAIL, v1())) == shorter);
        assert(body(fs, DROP as nat, x, p, rest) == call(fs, DROP as nat, x.drop_first(), shorter));
    }
}

/// An index's bits so far, as they are on the stack: the last one first.
pub open spec fn on_stack(digits: Bits) -> Bits
    decreases digits.len(),
{
    if digits.len() == 0 {
        seq![false]
    } else {
        seq![true, digits.last()] + on_stack(digits.drop_last())
    }
}

proof fn unpair_is(fs: Functions, digits: Bits, rest: Bits)
    requires on_bloop(fs),
    ensures
        call(fs, UNPAIR as nat, on_stack(digits) + rest, seq![]).len() == digits.len(),
        call(fs, AFTER as nat, on_stack(digits) + rest, seq![]) == rest,
    decreases digits.len(),
{
    defined(fs, UNPAIR);
    defined(fs, AFTER);
    let x = on_stack(digits) + rest;
    let (e, yes): (Bits, Bits) = (seq![], seq![true]);
    let (u, a) = (UNPAIR as nat, AFTER as nat);
    let y = x.drop_first();
    not_is(fs, e);
    not_is(fs, yes);
    body_calls(fs, u, x, e);
    body_calls(fs, a, x, e);
    body_calls(fs, u, y, yes);
    body_calls(fs, a, y, yes);
    assert(body(fs, u, x, e, v1()) == e && body(fs, a, x, e, v1()) == e);
    if digits.len() == 0 {
        assert(!x[0] && y =~= rest);
        // Nothing is left of the pairs.
        and_is(fs, e, body(fs, u, x, e, bit(false, one(UNPAIR, v0()))));
        let here = two(AND, one(NOT, v1()), v0());
        assert(body(fs, a, x, e, one(NOT, v1())) == yes);
        assert(body(fs, a, x, e, v0()) == rest);
        and_is(fs, yes, rest);
        assert(body(fs, a, x, e, here) == rest);
        and_is(fs, e, body(fs, a, x, e, one(AFTER, v0())));
        append_is(fs, e, rest);
        assert(e + rest =~= rest);
        assert(body(fs, a, x, e, two(AND, v1(), one(AFTER, v0()))) == e);
        assert(call(fs, a, x, e) == body(fs, a, x, e, definition(AFTER).step0));
        assert(call(fs, u, x, e) == body(fs, u, x, e, definition(UNPAIR).step0));
        assert(call(fs, a, x, e) == call(fs, APPEND as nat, e, rest));
    } else {
        // A 1, and then a bit.
        let (b, less) = (digits.last(), digits.drop_last());
        let z = on_stack(less) + rest;
        assert(x[0] && y =~= seq![b] + z && y.drop_first() =~= z && y[0] == b);
        unpair_is(fs, less, rest);
        assert(body(fs, u, y, yes, v1()) == yes && body(fs, a, y, yes, v1()) == yes);
        // The first bit of the pair.
        let other = two(UNPAIR, v0(), one(NOT, v1()));
        assert(body(fs, u, x, e, one(NOT, v1())) == yes);
        assert(body(fs, u, x, e, other) == call(fs, u, y, yes));
        and_is(fs, e, body(fs, u, x, e, bit(true, Term::E)));
        assert(body(fs, u, x, e, two(AND, v1(), bit(true, Term::E))) == e);
        append_is(fs, e, call(fs, u, y, yes));
        assert(e + call(fs, u, y, yes) =~= call(fs, u, y, yes));
        assert(call(fs, u, x, e) == call(fs, u, y, yes));
        assert(body(fs, a, x, e, one(NOT, v1())) == yes);
        assert(call(fs, a, x, e) == call(fs, a, y, yes));
        // And the second.
        assert(body(fs, u, y, yes, one(NOT, v1())) == e);
        assert(body(fs, a, y, yes, one(NOT, v1())) == e);
        if b {
            assert(body(fs, u, y, yes, other) == call(fs, u, z, e));
            assert(body(fs, u, y, yes, bit(true, Term::E)) =~= yes);
            and_is(fs, yes, yes);
            append_is(fs, yes, call(fs, u, z, e));
            assert(body(fs, u, y, yes, two(AND, v1(), bit(true, Term::E))) == yes);
            assert(call(fs, u, y, yes) == body(fs, u, y, yes, definition(UNPAIR).step1));
            assert(call(fs, u, y, yes) == call(fs, APPEND as nat, yes, call(fs, u, z, e)));
            assert(call(fs, a, y, yes) == body(fs, a, y, yes, definition(AFTER).step1));
            assert(call(fs, a, y, yes) == call(fs, a, z, e));
        } else {
            let t = bit(false, one(UNPAIR, v0()));
            assert(body(fs, u, y, yes, one(UNPAIR, v0())) == call(fs, u, z, e));
            assert(body(fs, u, y, yes, t) == seq![false] + call(fs, u, z, e));
            and_is(fs, yes, body(fs, u, y, yes, t));
            assert(body(fs, a, y, yes, one(AFTER, v0())) == call(fs, a, z, e));
            and_is(fs, yes, call(fs, a, z, e));
            and_is(fs, e, z);
            let here = two(AND, one(NOT, v1()), v0());
            assert(body(fs, a, y, yes, here) == e);
            append_is(fs, rest, e);
            assert(rest + e =~= rest);
            assert(call(fs, u, y, yes) == body(fs, u, y, yes, definition(UNPAIR).step0));
            assert(call(fs, u, y, yes) == seq![false] + call(fs, u, z, e));
            assert(call(fs, a, y, yes) == body(fs, a, y, yes, definition(AFTER).step0));
            assert(body(fs, a, y, yes, two(AND, v1(), one(AFTER, v0()))) == rest);
            assert(call(fs, a, y, yes) == call(fs, APPEND as nat, rest, e));
        }
    }
}

/// Whether these can be all bits of an index: its last one is a 1, and there are at
/// most 32.
pub open spec fn is_index(digits: Bits) -> bool {
    digits.len() == 0 || (digits.last() && digits.len() <= 32)
}

proof fn end_is(fs: Functions, digits: Bits, rest: Bits)
    requires on_bloop(fs),
    ensures
        call(fs, END as nat, on_stack(digits) + rest, seq![])
            == if is_index(digits) { rest } else { seq![] },
{
    defined(fs, END);
    defined(fs, LAST);
    let x = on_stack(digits) + rest;
    let e: Bits = seq![];
    if digits.len() == 0 {
        assert(!x[0] && x.drop_first() =~= rest);
    } else {
        let less = digits.drop_last();
        let (y, z) = (x.drop_first(), on_stack(less) + rest);
        assert(x[0] && y =~= seq![digits.last()] + z && y.drop_first() =~= z);
        body_calls(fs, END as nat, x, e);
        body_calls(fs, LAST as nat, y, e);
        assert(call(fs, END as nat, x, e) == call(fs, LAST as nat, y, e));
        if digits.last() {
            unpair_is(fs, less, rest);
            let bits = call(fs, UNPAIR as nat, z, e);
            let l = LAST as nat;
            body_bits(fs, l, y, e, ones(31), Term::E);
            assert(body(fs, l, y, e, with_bits(ones(31), Term::E)) =~= ones(31));
            assert(body(fs, l, y, e, one(UNPAIR, v0())) == bits);
            drop_is(fs, ones(31), bits);
            let too_many = two(DROP, with_bits(ones(31), Term::E), one(UNPAIR, v0()));
            let more = call(fs, DROP as nat, ones(31), bits);
            assert(body(fs, l, y, e, too_many) == more);
            not_is(fs, more);
            and_is(fs, call(fs, NOT as nat, more, e), rest);
            assert(body(fs, l, y, e, one(AFTER, v0())) == rest);
            assert(call(fs, l, y, e) == body(fs, l, y, e, definition(LAST).step1));
            assert(call(fs, l, y, e) == call(fs, AND as nat, call(fs, NOT as nat, more, e), rest));
            assert(more.len() > 0 <==> less.len() > 31);
        } else {
            assert(call(fs, LAST as nat, y, e) == body(fs, LAST as nat, y, e, Term::E));
        }
    }
}

// ------------------------------------------------------- One bit of a program

/// The new stack for a row, if this is below the top of the old one.
pub open spec fn put(fs: Functions, row: Row, rest: Bits) -> Bits {
    match row {
        Row::Then(kinds) => codes(kinds) + rest,
        Row::Index(kinds) => code(INDEX) + (seq![false] + (codes(kinds) + rest)),
        Row::Digit(b) => code(INDEX) + (seq![true, b] + rest),
        Row::End => call(fs, END as nat, rest, seq![]),
        Row::Never => seq![],
    }
}

pub open spec fn next(b: bool) -> u32 {
    if b { NEXT1 } else { NEXT0 }
}

/// The function for something of a kind looks at a stack whose top is of a later one.
proof fn next_from(fs: Functions, b: bool, from: u32, kind: u32, rest: Bits)
    requires on_bloop(fs), from <= kind < KINDS,
    ensures
        call(fs, (next(b) - from) as nat, ones((kind - from) as nat).push(false) + rest, seq![])
            == put(fs, row(kind, b), rest),
    decreases kind - from,
{
    let n = (next(b) - from) as u32;
    let x = ones((kind - from) as nat).push(false) + rest;
    let (f, e): (nat, Bits) = (n as nat, seq![]);
    defined(fs, n);
    assert(definition(n) == next_definition(n, from, b));
    body_calls(fs, f, x, e);
    if from == kind {
        assert(!x[0] && x.drop_first() =~= rest);
        assert(body(fs, f, x, e, v0()) == rest);
        match row(kind, b) {
            Row::Then(kinds) => body_bits(fs, f, x, e, codes(kinds), v0()),
            Row::Index(kinds) => {
                let bits = code(INDEX).push(false) + codes(kinds);
                body_bits(fs, f, x, e, bits, v0());
                assert(bits + rest =~= put(fs, row(kind, b), rest));
            }
            Row::Digit(d) => {
                let bits = code(INDEX).push(true).push(d);
                body_bits(fs, f, x, e, bits, v0());
                assert(bits + rest =~= put(fs, row(kind, b), rest));
            }
            _ => {}
        }
    } else {
        let y = ones((kind - from - 1) as nat).push(false) + rest;
        assert(x[0] && x.drop_first() =~= y);
        next_from(fs, b, (from + 1) as u32, kind, rest);
        assert(body(fs, f, x, e, one((n - 1) as u32, v0())) == call(fs, (n - 1) as nat, y, e));
    }
}

proof fn next_is(fs: Functions, b: bool, kind: u32, rest: Bits)
    requires on_bloop(fs), kind < KINDS,
    ensures
        call(fs, next(b) as nat, code(kind) + rest, seq![]) == put(fs, row(kind, b), rest),
        call(fs, next(b) as nat, seq![], seq![]) == Seq::<bool>::empty(),
{
    next_from(fs, b, 0, kind, rest);
    defined(fs, next(b));
}

// ------------------------------------------------------- What can still follow

/// Something on the stack, with an index's bits so far.
pub enum Item {
    Kind(u32),
    Index(Bits),
    Digit(Bits),
}

pub open spec fn stack(items: Seq<Item>) -> Bits
    decreases items.len(),
{
    if items.len() == 0 {
        seq![]
    } else {
        let top = match items[0] {
            Item::Kind(kind) => code(kind),
            Item::Index(digits) => code(INDEX) + on_stack(digits),
            Item::Digit(digits) => code(DIGIT) + on_stack(digits),
        };
        top + stack(items.drop_first())
    }
}

pub open spec fn items_of(kinds: Seq<u32>) -> Seq<Item> {
    kinds.map_values(|kind: u32| Item::Kind(kind))
}

/// What comes instead of something on top of the stack after a bit, if anything can.
pub open spec fn replaced(top: Item, b: bool) -> Option<Seq<Item>> {
    match top {
        Item::Kind(kind) => match row(kind, b) {
            Row::Then(kinds) => Some(items_of(kinds)),
            Row::Index(kinds) => Some(seq![Item::Index(seq![])] + items_of(kinds)),
            _ => None,
        },
        Item::Index(digits) => if b {
            Some(seq![Item::Digit(digits)])
        } else if is_index(digits) {
            Some(seq![])
        } else {
            None
        },
        Item::Digit(digits) => Some(seq![Item::Index(digits.push(b))]),
    }
}

/// Some bits of an index, the first one first, as they are in the format.
pub open spec fn in_format(digits: Bits) -> Bits
    decreases digits.len(),
{
    if digits.len() == 0 { seq![] } else { in_format(digits.drop_last()) + seq![true, digits.last()] }
}

pub open spec fn is_term(x: Bits) -> bool {
    exists|t: Term| x == #[trigger] encode_term(t)
}

pub open spec fn is_equation(x: Bits) -> bool {
    exists|e: Eqn| x == #[trigger] encode_eqn(e)
}

pub open spec fn is_fact(x: Bits) -> bool {
    exists|f: Fact| x == #[trigger] encode_fact(f)
}

pub open spec fn is_case(x: Bits) -> bool {
    exists|c: Case| x == #[trigger] encode_case(c)
}

pub open spec fn is_how(x: Bits) -> bool {
    exists|h: Option<Eqn>| x == #[trigger] encode_how(h)
}

pub open spec fn is_path(x: Bits) -> bool {
    exists|p: Seq<Step>| x == #[trigger] encode_path(p)
}

pub open spec fn is_some_path(x: Bits) -> bool {
    exists|p: Seq<Step>| p.len() > 0 && x == #[trigger] encode_path(p)
}

pub open spec fn is_number(x: Bits) -> bool {
    exists|n: u32| x == #[trigger] index(n as nat)
}

/// Whether this is a program that the decoder would accept.
pub open spec fn is_program(x: Bits) -> bool {
    exists|p: Program| x == #[trigger] encode(p) && has_paths(p)
}

pub open spec fn is_nonempty_program(x: Bits) -> bool {
    exists|p: Program| p.len() > 0 && x == #[trigger] encode(p) && has_paths(p)
}

/// Whether a string is all of what something on the stack stands for.
pub open spec fn fits(item: Item, x: Bits) -> bool {
    match item {
        Item::Index(digits) => is_number(in_format(digits) + x),
        Item::Digit(digits) => is_number(in_format(digits) + seq![true] + x),
        Item::Kind(kind) => if kind == COMMANDS {
            is_program(x)
        } else if kind == COMMAND0 || kind == COMMAND1 {
            is_nonempty_program(seq![kind == COMMAND1] + x)
        } else if kind == TERM {
            is_term(x)
        } else if kind == TERM0 || kind == TERM1 {
            is_term(seq![kind == TERM1] + x)
        } else if kind == BIT_TERM {
            x.len() > 0 && is_term(x.drop_first())
        } else if kind == FACT {
            is_fact(x)
        } else if kind == EQUATION {
            is_equation(x)
        } else if kind == CASE {
            is_case(x)
        } else if kind == HOW {
            is_how(x)
        } else if kind == PATH {
            is_some_path(x)
        } else if kind == PATH0 {
            is_some_path(seq![false] + x)
        } else if kind == BIT_PATH {
            x.len() > 0 && is_path(x.drop_first())
        } else if kind == MORE {
            is_path(x)
        } else if kind == MORE0 {
            is_path(seq![false] + x)
        } else {
            x.len() == 1
        },
    }
}

/// Whether a string is all of what a stack stands for: something for each thing on it.
pub open spec fn follows(items: Seq<Item>, x: Bits) -> bool
    decreases items.len(),
{
    if items.len() == 0 {
        x.len() == 0
    } else {
        exists|n: int| #![trigger x.take(n)] 0 <= n <= x.len() && fits(items[0], x.take(n))
            && follows(items.drop_first(), x.skip(n))
    }
}

proof fn follows_more(top: Item, rest: Seq<Item>, x: Bits, y: Bits)
    requires fits(top, x), follows(rest, y),
    ensures follows(seq![top] + rest, x + y),
{
    let items = seq![top] + rest;
    assert(items.drop_first() =~= rest);
    assert((x + y).take(x.len() as int) =~= x && (x + y).skip(x.len() as int) =~= y);
}

/// A string that follows a stack, split after what its top stands for.
proof fn follows_split(top: Item, rest: Seq<Item>, x: Bits) -> (parts: (Bits, Bits))
    requires follows(seq![top] + rest, x),
    ensures x == parts.0 + parts.1, fits(top, parts.0), follows(rest, parts.1),
{
    let items = seq![top] + rest;
    assert(items.drop_first() =~= rest);
    let n = choose|n: int| #![trigger x.take(n)] 0 <= n <= x.len() && fits(items[0], x.take(n))
        && follows(items.drop_first(), x.skip(n));
    assert(x =~= x.take(n) + x.skip(n));
    (x.take(n), x.skip(n))
}

proof fn follows_one(item: Item, x: Bits)
    ensures follows(seq![item], x) == fits(item, x),
{
    let none = Seq::<Item>::empty();
    assert(seq![item] + none =~= seq![item]);
    if fits(item, x) {
        follows_more(item, none, x, seq![]);
        assert(x + Seq::<bool>::empty() =~= x);
    }
    if follows(seq![item], x) {
        let (y, z) = follows_split(item, none, x);
        assert(y + z =~= y);
    }
}

proof fn follows_both(a: Seq<Item>, b: Seq<Item>, x: Bits, y: Bits)
    requires follows(a, x), follows(b, y),
    ensures follows(a + b, x + y),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b && x + y =~= y);
    } else {
        let less = a.drop_first();
        assert(a =~= seq![a[0]] + less);
        let (u, v) = follows_split(a[0], less, x);
        follows_both(less, b, v, y);
        follows_more(a[0], less + b, u, v + y);
        assert(seq![a[0]] + (less + b) =~= a + b && u + (v + y) =~= x + y);
    }
}

proof fn follows_apart(a: Seq<Item>, b: Seq<Item>, x: Bits) -> (parts: (Bits, Bits))
    requires follows(a + b, x),
    ensures x == parts.0 + parts.1, follows(a, parts.0), follows(b, parts.1),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b && seq![] + x =~= x);
        (seq![], x)
    } else {
        let less = a.drop_first();
        assert(a + b =~= seq![a[0]] + (less + b) && a =~= seq![a[0]] + less);
        let (u, v) = follows_split(a[0], less + b, x);
        let (w, z) = follows_apart(less, b, v);
        follows_more(a[0], less, u, w);
        assert(u + (w + z) =~= (u + w) + z);
        (u + w, z)
    }
}

// ----------------------------------------------------------------- An index

proof fn in_format_first(digits: Bits)
    requires digits.len() > 0,
    ensures in_format(digits) == seq![true, digits[0]] + in_format(digits.drop_first()),
    decreases digits.len(),
{
    let rest = digits.drop_first();
    if digits.len() == 1 {
        assert(in_format(digits.drop_last()) =~= seq![]);
        assert(in_format(digits) =~= seq![true, digits[0]]);
        assert(in_format(rest) =~= seq![]);
    } else {
        in_format_first(digits.drop_last());
        assert(digits.drop_last().drop_first() =~= rest.drop_last());
        assert(in_format(digits) =~= seq![true, digits[0]] + in_format(rest));
    }
}

/// An index ends with its first 0 that says so, and its last bit is a 1.
proof fn index_ends(n: nat, digits: Bits, after: Bits)
    requires index(n) == in_format(digits) + seq![false] + after,
    ensures
        after.len() == 0, digits.len() > 0 ==> digits.last() && n >= pow2((digits.len() - 1) as nat),
    decreases digits.len(),
{
    let all = in_format(digits) + seq![false] + after;
    if digits.len() == 0 {
        assert(!all[0]);
        assert(n == 0);
        assert(all.len() == 1 + after.len());
    } else {
        let less = digits.drop_first();
        in_format_first(digits);
        assert(all[0] && all[1] == digits[0]);
        assert(n > 0 && index(n) == seq![true, n % 2 == 1] + index(n / 2));
        assert(index(n)[1] == (n % 2 == 1));
        assert(index(n).skip(2) =~= index(n / 2));
        assert(all.skip(2) =~= in_format(less) + seq![false] + after);
        index_ends(n / 2, less, after);
        lemma2_to64();
        if less.len() == 0 {
            assert((in_format(less) + seq![false] + after)[0] == false);
            assert(n / 2 == 0);
            assert(digits.last() == digits[0]);
        } else {
            lemma_pow2_unfold((digits.len() - 1) as nat);
            assert(less.last() == digits.last());
        }
    }
}

/// Some bits that can be all bits of an index are those of one.
proof fn index_exists(digits: Bits) -> (n: nat)
    requires digits.len() == 0 || digits.last(),
    ensures index(n) == in_format(digits) + seq![false], n < pow2(digits.len()),
    decreases digits.len(),
{
    lemma2_to64();
    if digits.len() == 0 {
        assert(index(0) =~= in_format(digits) + seq![false]);
        0
    } else {
        let less = digits.drop_first();
        if less.len() > 0 { assert(less.last() == digits.last()); }
        let half = index_exists(less);
        let n = 2 * half + if digits[0] { 1nat } else { 0nat };
        in_format_first(digits);
        lemma_pow2_unfold(digits.len());
        if n == 0 {
            // Then half is 0, so there are no other bits, and this one is a 1.
            assert(index(half)[0] == false);
            if less.len() > 0 {
                in_format_first(less);
                assert((in_format(less) + seq![false])[0]);
            }
            assert(digits.last() == digits[0]);
        }
        assert(n / 2 == half && (n % 2 == 1) == digits[0]);
        assert(index(n) =~= in_format(digits) + seq![false]);
        n
    }
}

proof fn index_row(digits: Bits, b: bool, x: Bits)
    ensures
        fits(Item::Index(digits), seq![b] + x)
            == (replaced(Item::Index(digits), b) matches Some(new) && follows(new, x)),
        fits(Item::Digit(digits), seq![b] + x)
            == (replaced(Item::Digit(digits), b) matches Some(new) && follows(new, x)),
{
    let so_far = in_format(digits);
    follows_one(Item::Digit(digits), x);
    follows_one(Item::Index(digits.push(b)), x);
    assert(digits.push(b).drop_last() =~= digits);
    assert(so_far + seq![true] + (seq![b] + x) =~= in_format(digits.push(b)) + x);
    if b {
        assert(so_far + (seq![b] + x) =~= so_far + seq![true] + x);
    } else {
        assert(so_far + (seq![b] + x) =~= so_far + seq![false] + x);
        if fits(Item::Index(digits), seq![b] + x) {
            let n = choose|n: u32| so_far + (seq![b] + x) == #[trigger] index(n as nat);
            index_ends(n as nat, digits, x);
            lemma2_to64();
            if digits.len() > 32 {
                lemma2_to64_rest();
                lemma_pow2_strictly_increases(31, (digits.len() - 1) as nat);
                lemma_pow2_unfold(32);
                if digits.len() - 1 > 32 { lemma_pow2_strictly_increases(32, (digits.len() - 1) as nat); }
                assert(false);
            }
        }
        if is_index(digits) && x.len() == 0 {
            let n = index_exists(digits);
            lemma2_to64();
            lemma2_to64_rest();
            if digits.len() < 32 { lemma_pow2_strictly_increases(digits.len(), 32); }
            assert(so_far + (seq![b] + x) =~= index((n as u32) as nat));
        }
    }
}

// ------------------------------------------------------ The rows of the grammar

/// Whether a row says the right thing about a string that starts with this bit.
spec fn row_fits(kind: u32, b: bool, x: Bits) -> bool {
    fits(Item::Kind(kind), seq![b] + x)
        == (replaced(Item::Kind(kind), b) matches Some(new) && follows(new, x))
}

spec fn k(kind: u32) -> Item {
    Item::Kind(kind)
}

proof fn items_first(kind: u32, kinds: Seq<u32>)
    ensures items_of(seq![kind] + kinds) == seq![k(kind)] + items_of(kinds),
{
    assert(items_of(seq![kind] + kinds) =~= seq![k(kind)] + items_of(kinds));
}

proof fn two_bits(a: bool, b: bool, x: Bits)
    ensures
        seq![a] + (seq![b] + x) == seq![a, b] + x, (seq![a, b] + x)[0] == a,
        (seq![a, b] + x)[1] == b, (seq![a, b] + x).skip(2) == x,
        (seq![b] + x).drop_first() == x,
{
    assert(seq![a] + (seq![b] + x) =~= seq![a, b] + x);
    assert((seq![a, b] + x).skip(2) =~= x);
    assert((seq![b] + x).drop_first() =~= x);
}

proof fn simple_rows(kind: u32, b: bool, x: Bits)
    requires kind == TERM || kind == BIT_TERM || kind == PATH && !b || kind == BIT_PATH
        || kind == MORE && !b || kind == BIT,
    ensures row_fits(kind, b, x),
{
    two_bits(b, b, x);
    match row(kind, b) {
        Row::Then(kinds) => if kinds.len() == 1 {
            assert(items_of(kinds) =~= seq![k(kinds[0])]);
            follows_one(k(kinds[0]), x);
        } else {
            assert(items_of(kinds) =~= seq![]);
        },
        _ => {}
    }
}

proof fn term_rows(kind: u32, b: bool, x: Bits)
    requires kind == TERM0 || kind == TERM1,
    ensures row_fits(kind, b, x),
{
    let a = kind == TERM1;
    let y = seq![a, b] + x;
    two_bits(a, b, x);
    let none = Seq::<Item>::empty();
    if !a && !b {
        assert(items_of(seq![]) =~= none);
        if is_term(y) {
            let t = choose|t: Term| y == #[trigger] encode_term(t);
            assert(t == Term::E);
        }
        if x.len() == 0 { assert(y =~= encode_term(Term::E)); }
    } else if !a {
        assert(items_of(seq![BIT_TERM]) =~= seq![k(BIT_TERM)]);
        follows_one(k(BIT_TERM), x);
        if is_term(y) {
            let t = choose|t: Term| y == #[trigger] encode_term(t);
            if let Term::Bit(c, rest) = t {
                assert(x =~= seq![c] + encode_term(*rest));
                assert(x.drop_first() =~= encode_term(*rest));
            } else {
                assert(encode_term(t)[0] == y[0] && encode_term(t)[1] == y[1]);
                assert(false);
            }
        }
        if x.len() > 0 && is_term(x.drop_first()) {
            let rest = choose|t: Term| x.drop_first() == #[trigger] encode_term(t);
            assert(y =~= encode_term(Term::Bit(x[0], Box::new(rest))));
        }
    } else if !b {
        let number = Item::Index(seq![]);
        assert(seq![number] + items_of(seq![]) =~= seq![number]);
        follows_one(number, x);
        assert(in_format(seq![]) + x =~= x);
        if is_term(y) {
            let t = choose|t: Term| y == #[trigger] encode_term(t);
            if let Term::Var(n) = t {
                assert(x =~= index(n as nat));
            } else {
                assert(encode_term(t)[0] == y[0] && encode_term(t)[1] == y[1]);
                assert(false);
            }
        }
        if is_number(x) {
            let n = choose|n: u32| x == #[trigger] index(n as nat);
            assert(y =~= encode_term(Term::Var(n)));
        }
    } else {
        let (number, args) = (Item::Index(seq![]), items_of(seq![TERM, TERM]));
        assert(args =~= seq![k(TERM)] + seq![k(TERM)]);
        if is_term(y) {
            let t = choose|t: Term| y == #[trigger] encode_term(t);
            if let Term::Call(f, s, u) = t {
                let (i, s, u) = (index(f as nat), encode_term(*s), encode_term(*u));
                assert(x =~= i + (s + u));
                follows_one(k(TERM), u);
                follows_more(k(TERM), seq![k(TERM)], s, u);
                assert(in_format(seq![]) + i =~= i);
                follows_more(number, args, i, s + u);
            } else {
                assert(encode_term(t)[0] == y[0] && encode_term(t)[1] == y[1]);
                assert(false);
            }
        }
        if follows(seq![number] + args, x) {
            let (i, rest) = follows_split(number, args, x);
            let (s, u) = follows_split(k(TERM), seq![k(TERM)], rest);
            follows_one(k(TERM), u);
            assert(in_format(seq![]) + i =~= i);
            let f = choose|n: u32| i == #[trigger] index(n as nat);
            let s = choose|t: Term| s == #[trigger] encode_term(t);
            let u = choose|t: Term| u == #[trigger] encode_term(t);
            assert(y =~= encode_term(Term::Call(f, Box::new(s), Box::new(u))));
        }
    }
}

proof fn fact_rows(b: bool, x: Bits)
    ensures row_fits(FACT, b, x),
{
    two_bits(b, b, x);
    let y = seq![b] + x;
    let kind = if b { EQUATION } else { TERM };
    assert(items_of(seq![kind]) =~= seq![k(kind)]);
    follows_one(k(kind), x);
    if is_fact(y) {
        match choose|f: Fact| y == #[trigger] encode_fact(f) {
            Fact::Term(t) => { assert(!y[0] && x =~= encode_term(t)); }
            Fact::Eqn(e) => { assert(y[0] && x =~= encode_eqn(e)); }
        }
    }
    if !b && is_term(x) {
        let t = choose|t: Term| x == #[trigger] encode_term(t);
        assert(y =~= encode_fact(Fact::Term(t)));
    }
    if b && is_equation(x) {
        let e = choose|e: Eqn| x == #[trigger] encode_eqn(e);
        assert(y =~= encode_fact(Fact::Eqn(e)));
    }
}

proof fn equation_rows(b: bool, x: Bits)
    ensures row_fits(EQUATION, b, x),
{
    two_bits(b, b, x);
    let y = seq![b] + x;
    let number = Item::Index(seq![]);
    if b {
        assert(seq![number] + items_of(seq![]) =~= seq![number]);
        follows_one(number, x);
        assert(in_format(seq![]) + x =~= x);
        if is_equation(y) {
            let e = choose|e: Eqn| y == #[trigger] encode_eqn(e);
            if let Eqn::Thm(n) = e {
                assert(x =~= index(n as nat));
            } else {
                assert(encode_eqn(e)[0] == y[0]);
                assert(false);
            }
        }
        if is_number(x) {
            let n = choose|n: u32| x == #[trigger] index(n as nat);
            assert(y =~= encode_eqn(Eqn::Thm(n)));
        }
    } else {
        let case = items_of(seq![CASE]);
        assert(case =~= seq![k(CASE)]);
        if is_equation(y) {
            let e = choose|e: Eqn| y == #[trigger] encode_eqn(e);
            if let Eqn::Fn(f, c) = e {
                let (i, d) = (index(f as nat), encode_case(c));
                assert(x =~= i + d);
                follows_one(k(CASE), d);
                assert(in_format(seq![]) + i =~= i);
                follows_more(number, case, i, d);
            } else {
                assert(encode_eqn(e)[0] == y[0]);
                assert(false);
            }
        }
        if follows(seq![number] + case, x) {
            let (i, d) = follows_split(number, case, x);
            follows_one(k(CASE), d);
            assert(in_format(seq![]) + i =~= i);
            let f = choose|n: u32| i == #[trigger] index(n as nat);
            let c = choose|c: Case| d == #[trigger] encode_case(c);
            assert(y =~= encode_eqn(Eqn::Fn(f, c)));
        }
    }
}

proof fn case_and_how_rows(kind: u32, b: bool, x: Bits)
    requires kind == CASE || kind == HOW,
    ensures row_fits(kind, b, x),
{
    two_bits(b, b, x);
    let y = seq![b] + x;
    let none = Seq::<Item>::empty();
    assert(items_of(seq![]) =~= none);
    if kind == CASE {
        assert(items_of(seq![BIT]) =~= seq![k(BIT)]);
        follows_one(k(BIT), x);
        if is_case(y) {
            let c = choose|c: Case| y == #[trigger] encode_case(c);
            assert(y.len() == encode_case(c).len() && y[0] == encode_case(c)[0]);
        }
        if !b && x.len() == 0 { assert(y =~= encode_case(Case::E)); }
        if b && x.len() == 1 {
            assert(y =~= encode_case(if x[0] { Case::One } else { Case::Zero }));
        }
    } else {
        assert(items_of(seq![EQUATION]) =~= seq![k(EQUATION)]);
        follows_one(k(EQUATION), x);
        if is_how(y) {
            match choose|h: Option<Eqn>| y == #[trigger] encode_how(h) {
                Some(e) => { assert(!y[0] && x =~= encode_eqn(e)); }
                None => { assert(y[0] && x =~= seq![]); }
            }
        }
        if b && x.len() == 0 { assert(y =~= encode_how(None)); }
        if !b && is_equation(x) {
            let e = choose|e: Eqn| x == #[trigger] encode_eqn(e);
            assert(y =~= encode_how(Some(e)));
        }
    }
}

/// A path that isn't empty is a step, which isn't 00, and then a path.
proof fn path_step(a: bool, b: bool, x: Bits)
    ensures
        a || b ==> is_some_path(seq![a, b] + x) == is_path(x),
        a || b ==> is_path(seq![a, b] + x) == is_path(x),
        !is_some_path(seq![false, false] + x),
        is_path(seq![false, false] + x) == (x.len() == 0),
{
    let y = seq![a, b] + x;
    let zeros = seq![false, false] + x;
    two_bits(a, b, x);
    two_bits(false, false, x);
    if is_path(y) {
        let p = choose|p: Seq<Step>| y == #[trigger] encode_path(p);
        if a || b {
            assert(p.len() > 0);
            assert(x =~= encode_path(p.drop_first()));
        }
    }
    if (a || b) && is_path(x) {
        let p = choose|p: Seq<Step>| x == #[trigger] encode_path(p);
        let step = if !a { Step::S } else if !b { Step::A } else { Step::B };
        let more = seq![step] + p;
        assert(more.drop_first() =~= p);
        assert(y =~= encode_path(more));
    }
    if is_path(zeros) {
        let p = choose|p: Seq<Step>| zeros == #[trigger] encode_path(p);
        assert(p.len() == 0);
    }
    if is_some_path(zeros) {
        let p = choose|p: Seq<Step>| p.len() > 0 && zeros == #[trigger] encode_path(p);
        assert(false);
    }
    if x.len() == 0 { assert(zeros =~= encode_path(seq![])); }
}

proof fn path_rows(kind: u32, b: bool, x: Bits)
    requires kind == PATH && b || kind == PATH0 || kind == MORE && b || kind == MORE0,
    ensures row_fits(kind, b, x),
{
    let none = Seq::<Item>::empty();
    assert(items_of(seq![]) =~= none);
    assert(items_of(seq![MORE]) =~= seq![k(MORE)]);
    assert(items_of(seq![BIT_PATH]) =~= seq![k(BIT_PATH)]);
    follows_one(k(MORE), x);
    follows_one(k(BIT_PATH), x);
    if kind == PATH0 || kind == MORE0 {
        path_step(false, b, x);
        two_bits(false, b, x);
    } else if x.len() > 0 {
        path_step(true, x[0], x.drop_first());
        assert(seq![b] + x =~= seq![true, x[0]] + x.drop_first());
    } else if is_path(seq![b] + x) {
        let p = choose|p: Seq<Step>| seq![b] + x == #[trigger] encode_path(p);
        assert(encode_path(p).len() >= 2);
    }
}

proof fn program_from(first: Command, more: Program)
    requires has_path(first), has_paths(more),
    ensures is_nonempty_program(encode_command(first) + encode(more)),
{
    let all = seq![first] + more;
    assert(all.drop_first() =~= more);
    assert(has_paths(all)) by {
        assert forall|i: int| 0 <= i < all.len() implies has_path(#[trigger] all[i]) by {
            if i > 0 { assert(all[i] == more[i - 1]); }
        }
    }
    assert(encode(all) == encode_command(first) + encode(more));
}

proof fn program_apart(x: Bits) -> (parts: (Command, Program))
    requires is_nonempty_program(x),
    ensures
        x == encode_command(parts.0) + encode(parts.1), has_path(parts.0), has_paths(parts.1),
        is_program(encode(parts.1)),
{
    let p = choose|p: Program| p.len() > 0 && x == #[trigger] encode(p) && has_paths(p);
    let more = p.drop_first();
    assert(has_paths(more)) by {
        assert forall|i: int| 0 <= i < more.len() implies has_path(#[trigger] more[i]) by {
            assert(more[i] == p[i + 1]);
        }
    }
    (p[0], more)
}

proof fn commands_row(b: bool, x: Bits)
    ensures row_fits(COMMANDS, b, x),
{
    let kind = if b { COMMAND1 } else { COMMAND0 };
    assert(items_of(seq![kind]) =~= seq![k(kind)]);
    follows_one(k(kind), x);
    let y = seq![b] + x;
    if is_program(y) {
        let p = choose|p: Program| y == #[trigger] encode(p) && has_paths(p);
        assert(p.len() > 0);
    }
}

/// What starts with these bits is one kind of command, and then more commands.
proof fn first_bits(c: Command, more: Bits)
    ensures
        (encode_command(c) + more)[0] == (c is Induct || c is Qed),
        (encode_command(c) + more)[1] == (c is Rewrite || c is Qed),
{
    let x = encode_command(c);
    assert(x.len() >= 2 && (x + more)[0] == x[0] && (x + more)[1] == x[1]);
}

proof fn define_row(x: Bits)
    ensures row_fits(COMMAND0, false, x),
{
    let y = seq![false, false] + x;
    two_bits(false, false, x);
    let (t, c) = (k(TERM), k(COMMANDS));
    let items = items_of(seq![TERM, TERM, TERM, COMMANDS]);
    assert(items =~= seq![t] + (seq![t] + (seq![t] + seq![c])));
    if is_nonempty_program(y) {
        let (first, more) = program_apart(y);
        first_bits(first, encode(more));
        if let Command::Define(a, b, d) = first {
            let (a, b, d, z) = (encode_term(a), encode_term(b), encode_term(d), encode(more));
            assert(x =~= a + (b + (d + z)));
            follows_one(c, z);
            follows_more(t, seq![c], d, z);
            follows_more(t, seq![t] + seq![c], b, d + z);
            follows_more(t, seq![t] + (seq![t] + seq![c]), a, b + (d + z));
        }
    }
    if follows(items, x) {
        let (a, u) = follows_split(t, seq![t] + (seq![t] + seq![c]), x);
        let (b, v) = follows_split(t, seq![t] + seq![c], u);
        let (d, z) = follows_split(t, seq![c], v);
        follows_one(c, z);
        let a = choose|t: Term| a == #[trigger] encode_term(t);
        let b = choose|t: Term| b == #[trigger] encode_term(t);
        let d = choose|t: Term| d == #[trigger] encode_term(t);
        let more = choose|p: Program| z == #[trigger] encode(p) && has_paths(p);
        let first = Command::Define(a, b, d);
        program_from(first, more);
        assert(y =~= encode_command(first) + encode(more));
    }
}

proof fn rewrite_row(x: Bits)
    ensures row_fits(COMMAND0, true, x),
{
    let y = seq![false, true] + x;
    two_bits(false, true, x);
    let (f, p, h, c) = (k(FACT), k(PATH), k(HOW), k(COMMANDS));
    let items = items_of(seq![FACT, PATH, HOW, COMMANDS]);
    assert(items =~= seq![f] + (seq![p] + (seq![h] + seq![c])));
    if is_nonempty_program(y) {
        let (first, more) = program_apart(y);
        first_bits(first, encode(more));
        if let Command::Rewrite(fact, path, how) = first {
            let (a, b, d, z) = (encode_fact(fact), encode_path(path), encode_how(how), encode(more));
            assert(encode_command(first) =~= seq![false, true] + a + b + d);
            assert(x =~= a + (b + (d + z)));
            follows_one(c, z);
            follows_more(h, seq![c], d, z);
            follows_more(p, seq![h] + seq![c], b, d + z);
            follows_more(f, seq![p] + (seq![h] + seq![c]), a, b + (d + z));
        }
    }
    if follows(items, x) {
        let (a, u) = follows_split(f, seq![p] + (seq![h] + seq![c]), x);
        let (b, v) = follows_split(p, seq![h] + seq![c], u);
        let (d, z) = follows_split(h, seq![c], v);
        follows_one(c, z);
        let fact = choose|t: Fact| a == #[trigger] encode_fact(t);
        let path = choose|s: Seq<Step>| s.len() > 0 && b == #[trigger] encode_path(s);
        let how = choose|t: Option<Eqn>| d == #[trigger] encode_how(t);
        let more = choose|p: Program| z == #[trigger] encode(p) && has_paths(p);
        let first = Command::Rewrite(fact, path, how);
        program_from(first, more);
        assert(encode_command(first) =~= seq![false, true] + a + b + d);
        assert(y =~= encode_command(first) + encode(more));
    }
}

proof fn induct_row(x: Bits)
    ensures row_fits(COMMAND1, false, x),
{
    let y = seq![true, false] + x;
    two_bits(true, false, x);
    let (n, t, f, c) = (Item::Index(seq![]), k(TERM), k(FACT), k(COMMANDS));
    let items = seq![n] + items_of(seq![TERM, TERM, FACT, FACT, FACT, COMMANDS]);
    let four = seq![f] + seq![c];
    let three = seq![f] + four;
    let two = seq![f] + three;
    let one = seq![t] + two;
    let all = seq![t] + one;
    assert(items =~= seq![n] + all);
    if is_nonempty_program(y) {
        let (first, more) = program_apart(y);
        first_bits(first, encode(more));
        if let Command::Induct(g, p, q, a, b, d) = first {
            let (i, p, q) = (index(g as nat), encode_term(p), encode_term(q));
            let (a, b, d, z) = (encode_fact(a), encode_fact(b), encode_fact(d), encode(more));
            unique::regroup7(seq![true, false], i, p, q, a, b, d, z);
            assert(encode_command(first) + z == seq![true, false] + (i + (p + (q + (a + (b + (d + z)))))));
            unique::same_start(seq![true, false], x, seq![true, false], i + (p + (q + (a + (b + (d + z))))));
            follows_one(c, z);
            follows_more(f, seq![c], d, z);
            follows_more(f, four, b, d + z);
            follows_more(f, three, a, b + (d + z));
            follows_more(t, two, q, a + (b + (d + z)));
            follows_more(t, one, p, q + (a + (b + (d + z))));
            assert(in_format(seq![]) + i =~= i);
            follows_more(n, all, i, p + (q + (a + (b + (d + z)))));
        }
    }
    if follows(items, x) {
        let (i, r1) = follows_split(n, all, x);
        let (p, r2) = follows_split(t, one, r1);
        let (q, r3) = follows_split(t, two, r2);
        let (a, r4) = follows_split(f, three, r3);
        let (b, r5) = follows_split(f, four, r4);
        let (d, z) = follows_split(f, seq![c], r5);
        follows_one(c, z);
        assert(in_format(seq![]) + i =~= i);
        let gg = choose|n: u32| i == #[trigger] index(n as nat);
        let pp = choose|t: Term| p == #[trigger] encode_term(t);
        let qq = choose|t: Term| q == #[trigger] encode_term(t);
        let aa = choose|t: Fact| a == #[trigger] encode_fact(t);
        let bb = choose|t: Fact| b == #[trigger] encode_fact(t);
        let dd = choose|t: Fact| d == #[trigger] encode_fact(t);
        let more = choose|p: Program| z == #[trigger] encode(p) && has_paths(p);
        let first = Command::Induct(gg, pp, qq, aa, bb, dd);
        program_from(first, more);
        unique::regroup7(seq![true, false], i, p, q, a, b, d, z);
        assert(y == encode_command(first) + encode(more));
    }
}

proof fn qed_row(x: Bits)
    ensures row_fits(COMMAND1, true, x),
{
    let y = seq![true, true] + x;
    two_bits(true, true, x);
    let (e, t, c) = (k(EQUATION), k(TERM), k(COMMANDS));
    let items = items_of(seq![EQUATION, TERM, TERM, COMMANDS]);
    assert(items =~= seq![e] + (seq![t] + (seq![t] + seq![c])));
    if is_nonempty_program(y) {
        let (first, more) = program_apart(y);
        first_bits(first, encode(more));
        if let Command::Qed(eqn, l, r) = first {
            let (a, b, d, z) = (encode_eqn(eqn), encode_term(l), encode_term(r), encode(more));
            assert(x =~= a + (b + (d + z)));
            follows_one(c, z);
            follows_more(t, seq![c], d, z);
            follows_more(t, seq![t] + seq![c], b, d + z);
            follows_more(e, seq![t] + (seq![t] + seq![c]), a, b + (d + z));
        }
    }
    if follows(items, x) {
        let (a, u) = follows_split(e, seq![t] + (seq![t] + seq![c]), x);
        let (b, v) = follows_split(t, seq![t] + seq![c], u);
        let (d, z) = follows_split(t, seq![c], v);
        follows_one(c, z);
        let eqn = choose|q: Eqn| a == #[trigger] encode_eqn(q);
        let l = choose|t: Term| b == #[trigger] encode_term(t);
        let r = choose|t: Term| d == #[trigger] encode_term(t);
        let more = choose|p: Program| z == #[trigger] encode(p) && has_paths(p);
        let first = Command::Qed(eqn, l, r);
        program_from(first, more);
        assert(y =~= encode_command(first) + encode(more));
    }
}

/// Every row says the right thing.
proof fn every_row(kind: u32, b: bool, x: Bits)
    requires kind < INDEX,
    ensures row_fits(kind, b, x),
{
    if kind == COMMANDS {
        commands_row(b, x);
    } else if kind == COMMAND0 {
        if b { rewrite_row(x) } else { define_row(x) }
    } else if kind == COMMAND1 {
        if b { qed_row(x) } else { induct_row(x) }
    } else if kind == TERM0 || kind == TERM1 {
        term_rows(kind, b, x);
    } else if kind == FACT {
        fact_rows(b, x);
    } else if kind == EQUATION {
        equation_rows(b, x);
    } else if kind == CASE || kind == HOW {
        case_and_how_rows(kind, b, x);
    } else if kind == PATH && b || kind == PATH0 || kind == MORE && b || kind == MORE0 {
        path_rows(kind, b, x);
    } else {
        simple_rows(kind, b, x);
    }
}

// ------------------------------------------------------------- All together

pub open spec fn is_last(item: Item) -> bool {
    item == Item::Kind(COMMANDS) || item == Item::Kind(COMMAND0) || item == Item::Kind(COMMAND1)
}

/// Whether a stack is one that comes up: commands are at the bottom, and only there.
pub open spec fn is_stack(items: Seq<Item>) -> bool {
    &&& items.len() > 0
    &&& forall|i: int| 0 <= i < items.len() ==> {
        &&& #[trigger] is_last(items[i]) == (i == items.len() - 1)
        &&& items[i] matches Item::Kind(kind) ==> kind < INDEX
    }
}

/// The empty string is only for a program that ends here.
proof fn nothing_follows(items: Seq<Item>)
    requires is_stack(items),
    ensures follows(items, seq![]) == (items == seq![Item::Kind(COMMANDS)]),
{
    let (top, rest) = (items[0], items.drop_first());
    let e = Seq::<bool>::empty();
    assert(items =~= seq![top] + rest);
    assert(is_last(items[0]) == (items.len() == 1));
    if follows(items, e) {
        let (x, y) = follows_split(top, rest, e);
        assert(x =~= e);
        fits_nothing(top);
        if top != Item::Kind(COMMANDS) { assert(false); }
    }
    if items == seq![Item::Kind(COMMANDS)] {
        follows_one(top, e);
        let none: Program = seq![];
        assert(encode(none) =~= e && has_paths(none));
    }
}

proof fn index_is_odd(n: nat)
    ensures index(n).len() % 2 == 1, !index(n).last(),
    decreases n,
{
    if n > 0 {
        index_is_odd(n / 2);
        assert(index(n).last() == index(n / 2).last());
    }
}

proof fn in_format_is_even(digits: Bits)
    ensures in_format(digits).len() == 2 * digits.len(),
    decreases digits.len(),
{
    if digits.len() > 0 { in_format_is_even(digits.drop_last()); }
}

proof fn fits_nothing(item: Item)
    requires
        fits(item, seq![]), item matches Item::Kind(kind) ==> kind < INDEX,
    ensures item == Item::Kind(COMMANDS),
{
    let e = Seq::<bool>::empty();
    match item {
        Item::Index(digits) => {
            let n = choose|n: u32| in_format(digits) + e == #[trigger] index(n as nat);
            index_is_odd(n as nat);
            in_format_is_even(digits);
        }
        Item::Digit(digits) => {
            let x = in_format(digits) + seq![true] + e;
            let n = choose|n: u32| x == #[trigger] index(n as nat);
            index_is_odd(n as nat);
            assert(x.last());
        }
        Item::Kind(kind) => {
            let one = seq![kind == COMMAND1 || kind == TERM1] + e;
            assert(one.len() == 1);
            if kind == COMMAND0 || kind == COMMAND1 {
                assert(seq![kind == COMMAND1] + e =~= one);
                let (first, more) = program_apart(one);
                assert(encode_command(first).len() >= 2);
            } else if kind == TERM {
                let t = choose|t: Term| e == #[trigger] encode_term(t);
                assert(encode_term(t).len() >= 2);
            } else if kind == TERM0 || kind == TERM1 {
                let t = choose|t: Term| seq![kind == TERM1] + e == #[trigger] encode_term(t);
                assert(encode_term(t).len() >= 2);
            } else if kind == FACT {
                let f = choose|f: Fact| e == #[trigger] encode_fact(f);
                assert(encode_fact(f).len() >= 1);
            } else if kind == EQUATION {
                let q = choose|q: Eqn| e == #[trigger] encode_eqn(q);
                assert(encode_eqn(q).len() >= 1);
            } else if kind == CASE {
                let c = choose|c: Case| e == #[trigger] encode_case(c);
                assert(encode_case(c).len() >= 1);
            } else if kind == HOW {
                let h = choose|h: Option<Eqn>| e == #[trigger] encode_how(h);
                assert(encode_how(h).len() >= 1);
            } else if kind == PATH || kind == MORE {
                let p = choose|p: Seq<Step>| e == #[trigger] encode_path(p);
                assert(encode_path(p).len() >= 2);
            } else if kind == PATH0 || kind == MORE0 {
                let p = choose|p: Seq<Step>| seq![false] + e == #[trigger] encode_path(p);
                assert(encode_path(p).len() >= 2);
            }
        }
    }
}

/// What comes instead of something has commands only at its end, and only if that was at
/// the bottom of the stack.
proof fn new_items(top: Item, b: bool)
    requires top matches Item::Kind(kind) ==> kind < INDEX,
    ensures
        replaced(top, b) matches Some(new) ==> (is_last(top) ==> new.len() > 0)
            && forall|i: int| 0 <= i < new.len() ==> {
                &&& #[trigger] is_last(new[i]) == (is_last(top) && i == new.len() - 1)
                &&& new[i] matches Item::Kind(kind) ==> kind < INDEX
            },
{
    if let Some(new) = replaced(top, b) {
        assert(new.len() <= 7);
        assert forall|i: int| 0 <= i < new.len() implies
            #[trigger] is_last(new[i]) == (is_last(top) && i == new.len() - 1)
                && (new[i] matches Item::Kind(kind) ==> kind < INDEX) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {}
            else if i == 4 {} else if i == 5 {} else { assert(i == 6); }
        }
    }
}

/// The same as `row_fits`, for anything on the stack.
spec fn top_fits(top: Item, b: bool, x: Bits) -> bool {
    fits(top, seq![b] + x) == (replaced(top, b) matches Some(new) && follows(new, x))
}

/// A string can follow a stack if its first bit can, and the rest the new stack.
proof fn one_bit(items: Seq<Item>, b: bool, x: Bits)
    requires is_stack(items),
    ensures
        follows(items, seq![b] + x)
            == (replaced(items[0], b) matches Some(new) && follows(new + items.drop_first(), x)),
        replaced(items[0], b) matches Some(new) ==> is_stack(new + items.drop_first()),
{
    let (top, rest, y) = (items[0], items.drop_first(), seq![b] + x);
    assert(items =~= seq![top] + rest);
    assert(is_last(items[0]) == (items.len() == 1));
    assert forall|z: Bits| #[trigger] top_fits(top, b, z) by {
        match top {
            Item::Kind(kind) => { every_row(kind, b, z); assert(row_fits(kind, b, z)); }
            Item::Index(digits) => index_row(digits, b, z),
            Item::Digit(digits) => index_row(digits, b, z),
        }
    }
    if follows(items, y) {
        let (u, v) = follows_split(top, rest, y);
        if u.len() == 0 {
            assert(u =~= seq![]);
            fits_nothing(top);
            assert(rest.len() == 0 && v =~= y);
            assert(false);
        }
        let z = u.drop_first();
        assert(y[0] == b && (u + v)[0] == u[0]);
        assert(u =~= seq![b] + z);
        assert(top_fits(top, b, z));
        assert(y =~= seq![b] + (z + v));
        assert(x =~= y.drop_first() && y.drop_first() =~= z + v);
        follows_both(replaced(top, b)->0, rest, z, v);
    }
    if let Some(new) = replaced(top, b) {
        if follows(new + rest, x) {
            let (z, v) = follows_apart(new, rest, x);
            assert(top_fits(top, b, z));
            follows_more(top, rest, seq![b] + z, v);
            assert((seq![b] + z) + v =~= y);
        }
        let all = new + rest;
        new_items(top, b);
        assert forall|i: int| 0 <= i < all.len() implies
            #[trigger] is_last(all[i]) == (i == all.len() - 1)
                && (all[i] matches Item::Kind(kind) ==> kind < INDEX) by {
            if i >= new.len() {
                let j = i - new.len() + 1;
                assert(all[i] == items[j]);
                assert(is_last(items[j]) == (j == items.len() - 1));
            } else {
                assert(all[i] == new[i]);
                assert(is_last(new[i]) == (is_last(top) && i == new.len() - 1));
            }
        }
        assert(all.len() > 0);
        assert(is_stack(all));
    }
}

proof fn stack_of_kinds(kinds: Seq<u32>, rest: Seq<Item>)
    ensures stack(items_of(kinds) + rest) == codes(kinds) + stack(rest),
    decreases kinds.len(),
{
    let items = items_of(kinds) + rest;
    if kinds.len() == 0 {
        assert(items =~= rest && codes(kinds) + stack(rest) =~= stack(rest));
    } else {
        let less = kinds.drop_first();
        stack_of_kinds(less, rest);
        assert(items.drop_first() =~= items_of(less) + rest);
        assert(items[0] == Item::Kind(kinds[0]));
        assert(stack(items) =~= codes(kinds) + stack(rest));
    }
}

/// `NEXT0` and `NEXT1` do to a stack's bits what `replaced` says.
proof fn next_stack(fs: Functions, items: Seq<Item>, b: bool)
    requires on_bloop(fs), is_stack(items),
    ensures
        call(fs, next(b) as nat, stack(items), seq![]) == match replaced(items[0], b) {
            Some(new) => stack(new + items.drop_first()),
            None => seq![],
        },
{
    let (top, rest) = (items[0], items.drop_first());
    let below = stack(rest);
    assert(is_last(items[0]) == (items.len() == 1));
    match top {
        Item::Kind(kind) => {
            next_is(fs, b, kind, below);
            match row(kind, b) {
                Row::Then(kinds) => stack_of_kinds(kinds, rest),
                Row::Index(kinds) => {
                    stack_of_kinds(kinds, rest);
                    let new = seq![Item::Index(seq![])] + items_of(kinds) + rest;
                    assert(new.drop_first() =~= items_of(kinds) + rest);
                    assert(new[0] == Item::Index(seq![]));
                    assert(stack(new) =~= put(fs, row(kind, b), below));
                }
                _ => {}
            }
        }
        Item::Index(digits) => {
            let data = on_stack(digits) + below;
            assert(stack(items) =~= code(INDEX) + data);
            next_is(fs, b, INDEX, data);
            if b {
                let new = seq![Item::Digit(digits)] + rest;
                assert(new.drop_first() =~= rest && new[0] == Item::Digit(digits));
                assert(seq![DIGIT].drop_first() =~= seq![]);
                assert(codes(seq![DIGIT]) =~= code(DIGIT)) by {
                    assert(codes(seq![DIGIT].drop_first()) =~= seq![]);
                }
                assert(stack(new) =~= code(DIGIT) + data);
            } else {
                end_is(fs, digits, below);
                assert(Seq::<Item>::empty() + rest =~= rest);
            }
        }
        Item::Digit(digits) => {
            let data = on_stack(digits) + below;
            assert(stack(items) =~= code(DIGIT) + data);
            next_is(fs, b, DIGIT, data);
            let more = digits.push(b);
            assert(more.drop_last() =~= digits);
            let new = seq![Item::Index(more)] + rest;
            assert(new.drop_first() =~= rest && new[0] == Item::Index(more));
            assert(stack(new) =~= code(INDEX) + (seq![true, b] + data));
        }
    }
}

proof fn from_step(fs: Functions, x: Bits, p: Bits)
    requires on_bloop(fs), x.len() > 0,
    ensures
        call(fs, FROM as nat, x, p) == call(fs, FROM as nat, x.drop_first(),
            call(fs, next(x[0]) as nat, p, seq![])),
{
    let f = FROM as nat;
    defined(fs, FROM);
    body_calls(fs, f, x, p);
    let t = one(next(x[0]), v1());
    assert(body(fs, f, x, p, t) == call(fs, next(x[0]) as nat, p, seq![]));
    assert(call(fs, f, x, p) == body(fs, f, x, p, two(FROM, v0(), t)));
}

/// Nothing is accepted from an empty stack.
proof fn from_nothing(fs: Functions, x: Bits)
    requires on_bloop(fs),
    ensures call(fs, FROM as nat, x, seq![]) == Seq::<bool>::empty(),
    decreases x.len(),
{
    let (f, e): (nat, Bits) = (FROM as nat, seq![]);
    defined(fs, FROM);
    defined(fs, IS_END);
    body_calls(fs, f, x, e);
    if x.len() > 0 {
        next_is(fs, x[0], COMMANDS, e);
        from_nothing(fs, x.drop_first());
        from_step(fs, x, e);
    } else {
        assert(call(fs, f, x, e) == body(fs, f, x, e, one(IS_END, v1())));
        assert(call(fs, f, x, e) == call(fs, IS_END as nat, e, e));
        assert(call(fs, IS_END as nat, e, e) == body(fs, IS_END as nat, e, e, Term::E));
    }
}

proof fn from_is(fs: Functions, x: Bits, items: Seq<Item>)
    requires on_bloop(fs), is_stack(items),
    ensures
        call(fs, FROM as nat, x, stack(items)) == if follows(items, x) { seq![true] } else { seq![] },
    decreases x.len(),
{
    let (f, p) = (FROM as nat, stack(items));
    let e = Seq::<bool>::empty();
    defined(fs, FROM);
    body_calls(fs, f, x, p);
    if x.len() == 0 {
        nothing_follows(items);
        assert(x =~= e);
        defined(fs, IS_END);
        let g = IS_END as nat;
        body_calls(fs, g, p, e);
        assert(call(fs, f, x, p) == call(fs, g, p, e));
        let below = stack(items.drop_first());
        assert(is_last(items[0]) == (items.len() == 1));
        assert(ones(0) =~= seq![]);
        if items[0] == Item::Kind(COMMANDS) {
            assert(items =~= seq![Item::Kind(COMMANDS)]);
            assert(p =~= seq![false]);
            not_is(fs, e);
            assert(p.drop_first() =~= e);
            assert(call(fs, g, p, e) == call(fs, NOT as nat, e, e));
        } else {
            assert(p[0]);
            assert(items != seq![Item::Kind(COMMANDS)]);
        }
    } else {
        let (b, y) = (x[0], x.drop_first());
        assert(x =~= seq![b] + y);
        one_bit(items, b, y);
        next_stack(fs, items, b);
        let after = call(fs, next(b) as nat, p, e);
        from_step(fs, x, p);
        match replaced(items[0], b) {
            Some(new) => from_is(fs, y, new + items.drop_first()),
            None => from_nothing(fs, y),
        }
    }
}

/// `WELL_FORMED` says yes exactly to what the decoder accepts.
pub proof fn they_agree(fs: Functions, x: Bits)
    requires on_bloop(fs),
    ensures
        call(fs, WELL_FORMED as nat, x, seq![]) == if is_program(x) { seq![true] } else { seq![] },
{
    let (f, e): (nat, Bits) = (WELL_FORMED as nat, seq![]);
    let start = seq![Item::Kind(COMMANDS)];
    defined(fs, WELL_FORMED);
    body_calls(fs, f, x, e);
    body_bits(fs, f, x, e, code(COMMANDS), Term::E);
    assert(start.drop_first() =~= seq![]);
    assert(stack(start.drop_first()) =~= seq![]);
    assert(stack(start) == code(COMMANDS) + stack(start.drop_first()));
    assert(stack(start) =~= code(COMMANDS));
    assert(body(fs, f, x, e, with_bits(code(COMMANDS), Term::E)) =~= stack(start));
    if x.len() > 0 {
        let whole = bit(x[0], v0());
        assert(body(fs, f, x, e, whole) == seq![x[0]] + x.drop_first());
        assert(seq![x[0]] + x.drop_first() =~= x);
    } else {
        assert(x =~= e);
    }
    assert(call(fs, f, x, e) == call(fs, FROM as nat, x, stack(start)));
    assert(is_stack(start)) by { assert(is_last(start[0])); }
    from_is(fs, x, start);
    follows_one(start[0], x);
}

} // verus!
