//! Bloop as the lowest layer: the functions that it offers to a layer on top of it.
//!
//! Every layer's definitions start with those of the layer below, and so all start with
//! these. `AND` and `SAME` are for all layers. Besides them, a layer only offers its
//! `well_formed` to the next one, and `WELL_FORMED` is Bloop's: whether something is a
//! Bloop program, in the binary format. The others are helpers. They may change, so
//! nothing but a proof about this grammar should use them.
//!
//! `WELL_FORMED` reads a string a bit at a time, with a stack of what still has to come.
//! `spec/language.rs` says what the binary format is, and `row` follows that. What can
//! be on the stack is numbered, and number k is written as k ones and a 0.
//!
//! `agreement.rs` proves that this accepts exactly what the decoder does.

use crate::{Command, Tail, Term};
#[cfg(verus_only)]
use crate::{
    language::{self, Bits, Definition, Functions, functions_of},
    proof::{self, with_bits},
    soundness,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// Its second argument if the first isn't empty, and otherwise nothing.
pub const AND: u32 = 0;

/// Its first argument.
pub const SAME: u32 = 1;

/// Whether its first argument is a Bloop program.
pub const WELL_FORMED: u32 = 50;

// ------------------------------------------------------------------- Helpers

/// 1 if x is empty, and otherwise nothing.
pub const NOT: u32 = 2;

/// x, and then p.
pub const APPEND: u32 = 3;

/// x without its first bit.
pub const TAIL: u32 = 4;

/// p without as many bits as x has.
pub const DROP: u32 = 5;

/// For pairs of a 1 and a bit, then a 0, and then anything: those bits. If p isn't
/// empty, x starts in a pair.
pub const UNPAIR: u32 = 6;

/// For the same: what comes after the 0.
pub const AFTER: u32 = 7;

/// The rest of the stack at the end of an index, after a pair whose bit is x's first.
pub const LAST: u32 = 8;

/// The rest of the stack at the end of an index, whose pairs x starts with.
pub const END: u32 = 9;

/// The new stack after a 0, for a stack x. This is for `COMMANDS` on top of it, and goes
/// on to the function before it for anything else. That is for the next kind of thing,
/// and so on.
pub const NEXT0: u32 = END + KINDS;

/// The same after a 1.
pub const NEXT1: u32 = NEXT0 + KINDS;

/// 1 if a program can end with the stack x, and otherwise nothing.
pub const IS_END: u32 = 48;

/// Whether x can follow, for a stack p.
pub const FROM: u32 = 49;

// ------------------------------------------------- What can be on the stack

/// Any number of commands, and then the end.
pub const COMMANDS: u32 = 0;
/// A command that starts with this bit.
pub const COMMAND0: u32 = 1;
pub const COMMAND1: u32 = 2;
/// A term, and one that starts with this bit.
pub const TERM: u32 = 3;
pub const TERM0: u32 = 4;
pub const TERM1: u32 = 5;
/// Any bit, and then a term.
pub const BIT_TERM: u32 = 6;
pub const FACT: u32 = 7;
pub const EQUATION: u32 = 8;
/// Which equation of a function: for e, 0, or 1.
pub const CASE: u32 = 9;
/// How a rewrite does it: with an equation, or by normalizing.
pub const HOW: u32 = 10;
/// A path that isn't empty, and one that starts with a 0.
pub const PATH: u32 = 11;
pub const PATH0: u32 = 12;
/// Any bit, and then the rest of a path.
pub const BIT_PATH: u32 = 13;
/// The rest of a path, and one that starts with a 0.
pub const MORE: u32 = 14;
pub const MORE0: u32 = 15;
/// Any bit.
pub const BIT: u32 = 16;
/// The rest of an index. Below it are the index's bits so far, the last one first, each
/// after a 1, and then a 0.
pub const INDEX: u32 = 17;
/// The same, when one more bit of it follows.
pub const DIGIT: u32 = 18;

/// How many there are.
pub const KINDS: u32 = 19;

/// What comes instead of the top of the stack, after a bit.
#[cfg(verus_only)]
pub enum Row {
    /// These.
    Then(Seq<u32>),
    /// An index, without any bits yet, and then these.
    Index(Seq<u32>),
    /// One more bit of an index.
    Digit(bool),
    /// An index ends here.
    End,
    /// Nothing may follow at all.
    Never,
}

/// The grammar.
pub open spec fn row(kind: u32, bit: bool) -> Row {
    if kind == COMMANDS {
        Row::Then(if bit { seq![COMMAND1] } else { seq![COMMAND0] })
    } else if kind == COMMAND0 {
        // A definition, and a rewrite.
        Row::Then(if bit { seq![FACT, PATH, HOW, COMMANDS] } else { seq![TERM, TERM, TERM, COMMANDS] })
    } else if kind == COMMAND1 {
        // An induction, and a qed.
        if bit {
            Row::Then(seq![EQUATION, TERM, TERM, COMMANDS])
        } else {
            Row::Index(seq![TERM, TERM, FACT, FACT, FACT, COMMANDS])
        }
    } else if kind == TERM {
        Row::Then(if bit { seq![TERM1] } else { seq![TERM0] })
    } else if kind == TERM0 {
        // Nothing, and a bit.
        Row::Then(if bit { seq![BIT_TERM] } else { seq![] })
    } else if kind == TERM1 {
        // A variable, and a call.
        Row::Index(if bit { seq![TERM, TERM] } else { seq![] })
    } else if kind == BIT_TERM {
        Row::Then(seq![TERM])
    } else if kind == FACT {
        Row::Then(if bit { seq![EQUATION] } else { seq![TERM] })
    } else if kind == EQUATION {
        // That of a function, and a theorem.
        Row::Index(if bit { seq![] } else { seq![CASE] })
    } else if kind == CASE {
        Row::Then(if bit { seq![BIT] } else { seq![] })
    } else if kind == HOW {
        Row::Then(if bit { seq![] } else { seq![EQUATION] })
    } else if kind == PATH {
        Row::Then(if bit { seq![BIT_PATH] } else { seq![PATH0] })
    } else if kind == PATH0 {
        if bit { Row::Then(seq![MORE]) } else { Row::Never }
    } else if kind == BIT_PATH {
        Row::Then(seq![MORE])
    } else if kind == MORE {
        Row::Then(if bit { seq![BIT_PATH] } else { seq![MORE0] })
    } else if kind == MORE0 {
        Row::Then(if bit { seq![MORE] } else { seq![] })
    } else if kind == BIT {
        Row::Then(seq![])
    } else if kind == INDEX {
        if bit { Row::Then(seq![DIGIT]) } else { Row::End }
    } else {
        Row::Digit(bit)
    }
}

pub open spec fn ones(n: nat) -> Bits {
    Seq::new(n, |i: int| true)
}

/// How something is written on the stack.
pub open spec fn code(kind: u32) -> Bits {
    ones(kind as nat).push(false)
}

pub open spec fn codes(kinds: Seq<u32>) -> Bits
    decreases kinds.len(),
{
    if kinds.len() == 0 { seq![] } else { code(kinds[0]) + codes(kinds.drop_first()) }
}

// ----------------------------------------------------------- The definitions

pub open spec fn v0() -> language::Term {
    language::Term::Var(0)
}

pub open spec fn v1() -> language::Term {
    language::Term::Var(1)
}

pub open spec fn two(f: u32, x: language::Term, y: language::Term) -> language::Term {
    language::Term::Call(f, Box::new(x), Box::new(y))
}

pub open spec fn one(f: u32, x: language::Term) -> language::Term {
    two(f, x, language::Term::E)
}

/// The new stack for a row, where v0 is what is below the top of the old one.
pub open spec fn new_stack(row: Row) -> language::Term {
    match row {
        Row::Then(kinds) => with_bits(codes(kinds), v0()),
        Row::Index(kinds) => with_bits(code(INDEX).push(false) + codes(kinds), v0()),
        Row::Digit(bit) => with_bits(code(INDEX).push(true).push(bit), v0()),
        Row::End => one(END, v0()),
        Row::Never => language::Term::E,
    }
}

/// The function `fN` of those for `NEXT0` or `NEXT1`, for something on top of the stack.
pub open spec fn next_definition(n: u32, kind: u32, bit: bool) -> Definition {
    let e = language::Term::E;
    let other = if kind + 1 < KINDS { one((n - 1) as u32, v0()) } else { e };
    Definition { base: e, step0: new_stack(row(kind, bit)), step1: other }
}

pub open spec fn bit(b: bool, t: language::Term) -> language::Term {
    language::Term::Bit(b, Box::new(t))
}

/// Bloop's functions, by number.
pub open spec fn definition(n: u32) -> Definition {
    let e = language::Term::E;
    let yes = bit(true, e);
    if n == AND {
        Definition { base: e, step0: v1(), step1: v1() }
    } else if n == SAME {
        Definition { base: e, step0: bit(false, v0()), step1: bit(true, v0()) }
    } else if n == NOT {
        Definition { base: yes, step0: e, step1: e }
    } else if n == APPEND {
        let rest = two(APPEND, v0(), v1());
        Definition { base: v1(), step0: bit(false, rest), step1: bit(true, rest) }
    } else if n == TAIL {
        Definition { base: e, step0: v0(), step1: v0() }
    } else if n == DROP {
        let rest = two(DROP, v0(), one(TAIL, v1()));
        Definition { base: v1(), step0: rest, step1: rest }
    } else if n == UNPAIR {
        let other = two(UNPAIR, v0(), one(NOT, v1()));
        Definition {
            base: e,
            step0: two(AND, v1(), bit(false, one(UNPAIR, v0()))),
            step1: two(APPEND, two(AND, v1(), yes), other),
        }
    } else if n == AFTER {
        let here = two(AND, one(NOT, v1()), v0());
        Definition {
            base: e,
            step0: two(APPEND, two(AND, v1(), one(AFTER, v0())), here),
            step1: two(AFTER, v0(), one(NOT, v1())),
        }
    } else if n == LAST {
        // The last bit of an index has to be a 1, and there are at most 31 others.
        let too_many = two(DROP, with_bits(ones(31), e), one(UNPAIR, v0()));
        Definition { base: e, step0: e, step1: two(AND, one(NOT, too_many), one(AFTER, v0())) }
    } else if n == END {
        Definition { base: e, step0: v0(), step1: one(LAST, v0()) }
    } else if n <= NEXT0 {
        next_definition(n, (NEXT0 - n) as u32, false)
    } else if n <= NEXT1 {
        next_definition(n, (NEXT1 - n) as u32, true)
    } else if n == IS_END {
        Definition { base: e, step0: one(NOT, v0()), step1: e }
    } else if n == FROM {
        let after = |next: u32| two(FROM, v0(), one(next, v1()));
        Definition { base: one(IS_END, v1()), step0: after(NEXT0), step1: after(NEXT1) }
    } else {
        let whole = |x: language::Term| two(FROM, x, with_bits(code(COMMANDS), e));
        Definition { base: whole(e), step0: whole(bit(false, v0())), step1: whole(bit(true, v0())) }
    }
}

pub open spec fn bloop_functions() -> Functions {
    Seq::new((WELL_FORMED + 1) as nat, |n: int| definition(n as u32))
}

// --------------------------------------------------------- To build all that

pub(crate) fn call(f: u32, a: Term, b: Term) -> (t: Term)
    ensures proof::term(t) == two(f, proof::term(a), proof::term(b)),
{
    Term { bits: Vec::new(), tail: Tail::Call(f, Box::new(a), Box::new(b)) }
}

pub(crate) fn empty() -> (t: Term)
    ensures proof::term(t) == language::Term::E,
{
    Term { bits: Vec::new(), tail: Tail::E }
}

pub(crate) fn var(x: u32) -> (t: Term)
    ensures proof::term(t) == language::Term::Var(x), t.bits@.len() == 0,
{
    Term { bits: Vec::new(), tail: Tail::Var(x) }
}

/// The term `fN x e`.
pub(crate) fn of(f: u32, x: Term) -> (t: Term)
    ensures proof::term(t) == one(f, proof::term(x)),
{
    call(f, x, empty())
}

/// Some bits, and then a term.
fn after(bits: Vec<bool>, t: Term) -> (r: Term)
    ensures proof::term(r) == with_bits(bits@, proof::term(t)),
{
    let ghost (first, others) = (bits@, t.bits@);
    let (mut bits, mut t) = (bits, t);
    bits.append(&mut t.bits);
    std::mem::swap(&mut t.bits, &mut bits);
    proof {
        crate::store::bits_twice(first, others, proof::tail(t.tail));
    }
    t
}

pub(crate) fn after_bit(b: bool, t: Term) -> (r: Term)
    ensures proof::term(r) == bit(b, proof::term(t)),
{
    let mut bits: Vec<bool> = Vec::new();
    bits.push(b);
    proof {
        assert(bits@.drop_first() =~= seq![]);
        reveal_with_fuel(with_bits, 2);
    }
    after(bits, t)
}

fn push_ones(bits: &mut Vec<bool>, n: u32)
    ensures final(bits)@ == old(bits)@ + ones(n as nat),
{
    let mut i = 0;
    let ghost first = bits@;
    proof { assert(bits@ =~= first + ones(0)); }
    while i < n
        invariant i <= n, bits@ == first + ones(i as nat),
        decreases n - i,
    {
        bits.push(true);
        i += 1;
        proof { assert(bits@ =~= first + ones(i as nat)); }
    }
}

fn push_code(bits: &mut Vec<bool>, kind: u32)
    ensures final(bits)@ == old(bits)@ + code(kind),
{
    let ghost first = bits@;
    push_ones(bits, kind);
    bits.push(false);
    proof { assert(bits@ =~= first + code(kind)); }
}

fn push_codes(bits: &mut Vec<bool>, kinds: &[u32])
    ensures final(bits)@ == old(bits)@ + codes(kinds@),
{
    let ghost first = bits@;
    let mut i = 0;
    let count = kinds.len();
    proof {
        assert(kinds@.skip(0) =~= kinds@);
        assert(first + codes(kinds@) =~= bits@ + codes(kinds@.skip(0)));
    }
    while i < count
        invariant
            i <= count, count == kinds@.len(), first + codes(kinds@) == bits@ + codes(kinds@.skip(i as int)),
        decreases count - i,
    {
        let ghost before = bits@;
        push_code(bits, kinds[i]);
        proof {
            let rest = kinds@.skip(i as int);
            assert(rest.drop_first() =~= kinds@.skip(i + 1));
            assert(before + (code(rest[0]) + codes(rest.drop_first()))
                =~= before + code(rest[0]) + codes(rest.drop_first()));
        }
        i += 1;
    }
    proof {
        assert(kinds@.skip(i as int) =~= seq![]);
        assert(bits@ + codes(seq![]) =~= bits@);
    }
}

fn then(kinds: &[u32]) -> (t: Term)
    ensures forall|same: Seq<u32>| same =~= kinds@
        ==> proof::term(t) == #[trigger] new_stack(Row::Then(same)),
{
    let mut bits: Vec<bool> = Vec::new();
    push_codes(&mut bits, kinds);
    proof { assert(bits@ =~= codes(kinds@)); }
    after(bits, var(0))
}

fn index(kinds: &[u32]) -> (t: Term)
    ensures forall|same: Seq<u32>| same =~= kinds@
        ==> proof::term(t) == #[trigger] new_stack(Row::Index(same)),
{
    let mut bits: Vec<bool> = Vec::new();
    push_code(&mut bits, INDEX);
    bits.push(false);
    push_codes(&mut bits, kinds);
    proof { assert(bits@ =~= code(INDEX).push(false) + codes(kinds@)); }
    after(bits, var(0))
}

/// The new stack for a row of the grammar. This says again what `row` does.
fn row_term(kind: u32, b: bool) -> (t: Term)
    requires kind < KINDS,
    ensures proof::term(t) == new_stack(row(kind, b)),
{
    match (kind, b) {
        (COMMANDS, false) => then(&[COMMAND0]),
        (COMMANDS, true) => then(&[COMMAND1]),
        (COMMAND0, false) => then(&[TERM, TERM, TERM, COMMANDS]),
        (COMMAND0, true) => then(&[FACT, PATH, HOW, COMMANDS]),
        (COMMAND1, false) => index(&[TERM, TERM, FACT, FACT, FACT, COMMANDS]),
        (COMMAND1, true) => then(&[EQUATION, TERM, TERM, COMMANDS]),
        (TERM, false) => then(&[TERM0]),
        (TERM, true) => then(&[TERM1]),
        (TERM0, false) => then(&[]),
        (TERM0, true) => then(&[BIT_TERM]),
        (TERM1, false) => index(&[]),
        (TERM1, true) => index(&[TERM, TERM]),
        (BIT_TERM, _) => then(&[TERM]),
        (FACT, false) => then(&[TERM]),
        (FACT, true) => then(&[EQUATION]),
        (EQUATION, false) => index(&[CASE]),
        (EQUATION, true) => index(&[]),
        (CASE, false) => then(&[]),
        (CASE, true) => then(&[BIT]),
        (HOW, false) => then(&[EQUATION]),
        (HOW, true) => then(&[]),
        (PATH, false) => then(&[PATH0]),
        (PATH, true) => then(&[BIT_PATH]),
        (PATH0, false) => empty(),
        (PATH0, true) => then(&[MORE]),
        (BIT_PATH, _) => then(&[MORE]),
        (MORE, false) => then(&[MORE0]),
        (MORE, true) => then(&[BIT_PATH]),
        (MORE0, false) => then(&[]),
        (MORE0, true) => then(&[MORE]),
        (BIT, _) => then(&[]),
        (INDEX, false) => of(END, var(0)),
        (INDEX, true) => then(&[DIGIT]),
        _ => {
            let mut bits: Vec<bool> = Vec::new();
            push_code(&mut bits, INDEX);
            bits.push(true);
            bits.push(b);
            proof { assert(bits@ =~= code(INDEX).push(true).push(b)); }
            after(bits, var(0))
        }
    }
}

pub open spec fn is_definition(bodies: [Term; 3], d: Definition) -> bool {
    proof::term(bodies[0]) == d.base && proof::term(bodies[1]) == d.step0
        && proof::term(bodies[2]) == d.step1
}

fn next_bodies(n: u32, kind: u32, b: bool) -> (bodies: [Term; 3])
    requires kind < KINDS, n > 0,
    ensures is_definition(bodies, next_definition(n, kind, b)),
{
    let other = if kind + 1 < KINDS { of(n - 1, var(0)) } else { empty() };
    [empty(), row_term(kind, b), other]
}

fn bodies(n: u32) -> (bodies: [Term; 3])
    requires n <= WELL_FORMED,
    ensures is_definition(bodies, definition(n)),
{
    let yes = || -> (t: Term) ensures proof::term(t) == bit(true, language::Term::E) {
        after_bit(true, empty())
    };
    if END < n && n <= NEXT0 {
        return next_bodies(n, NEXT0 - n, false);
    }
    if NEXT0 < n && n <= NEXT1 {
        return next_bodies(n, NEXT1 - n, true);
    }
    match n {
        AND => [empty(), var(1), var(1)],
        SAME => [empty(), after_bit(false, var(0)), after_bit(true, var(0))],
        NOT => [yes(), empty(), empty()],
        APPEND => [
            var(1), after_bit(false, call(APPEND, var(0), var(1))),
            after_bit(true, call(APPEND, var(0), var(1))),
        ],
        TAIL => [empty(), var(0), var(0)],
        DROP => [
            var(1), call(DROP, var(0), of(TAIL, var(1))), call(DROP, var(0), of(TAIL, var(1))),
        ],
        UNPAIR => [
            empty(),
            call(AND, var(1), after_bit(false, of(UNPAIR, var(0)))),
            call(APPEND, call(AND, var(1), yes()), call(UNPAIR, var(0), of(NOT, var(1)))),
        ],
        AFTER => [
            empty(),
            call(APPEND, call(AND, var(1), of(AFTER, var(0))), call(AND, of(NOT, var(1)), var(0))),
            call(AFTER, var(0), of(NOT, var(1))),
        ],
        LAST => {
            let mut most: Vec<bool> = Vec::new();
            push_ones(&mut most, 31);
            proof { assert(most@ =~= ones(31)); }
            let too_many = call(DROP, after(most, empty()), of(UNPAIR, var(0)));
            [empty(), empty(), call(AND, of(NOT, too_many), of(AFTER, var(0)))]
        }
        END => [empty(), var(0), of(LAST, var(0))],
        IS_END => [empty(), of(NOT, var(0)), empty()],
        FROM => [
            of(IS_END, var(1)), call(FROM, var(0), of(NEXT0, var(1))),
            call(FROM, var(0), of(NEXT1, var(1))),
        ],
        _ => {
            let whole = |x: Term| -> (t: Term)
                ensures proof::term(t)
                    == two(FROM, proof::term(x), with_bits(code(COMMANDS), language::Term::E)),
            {
                let mut start: Vec<bool> = Vec::new();
                push_code(&mut start, COMMANDS);
                proof { assert(start@ =~= code(COMMANDS)); }
                call(FROM, x, after(start, empty()))
            };
            [whole(empty()), whole(after_bit(false, var(0))), whole(after_bit(true, var(0)))]
        }
    }
}

/// The definitions of these functions. Every layer's start with them.
pub fn definitions() -> (definitions: Vec<Command>)
    ensures functions_of(proof::program(definitions@)) == bloop_functions(),
{
    let mut all: Vec<Command> = Vec::new();
    let mut n = 0;
    proof {
        assert(proof::program(all@) =~= seq![]);
        assert(functions_of(proof::program(all@)) =~= bloop_functions().take(0));
    }
    while n <= WELL_FORMED
        invariant
            n <= WELL_FORMED + 1,
            functions_of(proof::program(all@)) == bloop_functions().take(n as int),
        decreases WELL_FORMED + 1 - n,
    {
        let ghost before = proof::program(all@);
        let command = Command::Define(bodies(n));
        all.push(command);
        proof {
            let c = proof::command(command);
            assert(proof::program(all@) =~= before.push(c));
            soundness::functions_push(before, c);
            assert(bloop_functions().take(n + 1) =~= bloop_functions().take(n as int).push(definition(n)));
            assert(functions_of(proof::program(all@)) =~= bloop_functions().take(n + 1));
        }
        n += 1;
    }
    proof { assert(bloop_functions().take(n as int) =~= bloop_functions()); }
    all
}

} // verus!
