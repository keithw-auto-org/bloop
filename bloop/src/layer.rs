//! Languages on top of Bloop, and what a text in one of them says.
//!
//! A layer is made of seven functions, written in Bloop. There are two steps from a
//! text to a Bloop program, and each has one function that defines it, one that says
//! what it ignores, and one that goes back:
//!
//! | | Text to program | Program to Bloop |
//! | --- | --- | --- |
//! | What defines the step | `print` | `lower` |
//! | What it ignores | `tokenize` | `canonicalize` |
//! | The way back | `parse` | `lift` |
//!
//! The seventh is `well_formed`, which says what the layer's programs are.
//!
//! The ways back don't have to be trusted. `parse` is only a guess: the text and what
//! is printed for the guess have to have the same tokens, which is checked for each
//! text. Six equations have to be proved, in Bloop. All are only for programs P that
//! are well-formed, and say nothing about anything else:
//!
//! 1. `parse (print P) = P`, so a text can't be read in two ways.
//! 2. `tokenize (print P) = print P`, so what is printed is a text of P itself.
//! 3. `canonicalize P = lift (lower P)`, so everything that a person sees matters for
//!    what the text is lowered to, but for what `canonicalize` makes the same.
//! 4. `lower (canonicalize P) = lower P`, so what `canonicalize` makes the same really
//!    doesn't matter.
//! 5. `well_formed (canonicalize P)`, so the canonical form of a program is a program
//!    too. As for any condition, everything but nothing means yes. As an equation, that
//!    is `and (well_formed (canonicalize P)) 1 = 1`.
//! 6. `below (lower P)`, where `below` is what the layer below calls well-formed. So
//!    every program stands for something. For now, that layer is always Bloop itself:
//!    see `grammar.rs`.
//!
//! The third and fourth together say that programs have the same canonical form exactly
//! if they are lowered to the same.
//!
//! No equation is about texts in general. What there is to say about them follows from
//! the first one. If a text is that of some program, then `parse` finds that program. So
//! if a text is refused for not being one, there is no program that it's the text of.
//!
//! Here, a text is any string of bits. That has to be whole bytes to be in a file, which
//! a layer could forget.
//!
//! A layer's definitions start with those of the layer below. What a layer may use of
//! that is only its `well_formed`, and two functions that are the same for all layers:
//! `AND`, which the equations use to say when they have to hold, and `SAME`, which gives
//! its argument, for where a layer has nothing to do.
//!
//! Nothing can say that `print` and `lower` are right. They define the language: a
//! program has no other meaning than the one that lowering it gives.

use crate::check::check_commands;
use crate::claims::{check_claims, check_claims_in};
use crate::grammar::{AND, SAME, WELL_FORMED, after_bit, call, empty, of, var};
use crate::decode::{Packed, bits_of, decode, error};
#[cfg(verus_only)]
use crate::decode::Source;
use crate::runner::{Runner, starts_with_bloop};
use crate::{Command, Eqn, Result, Term};
#[cfg(verus_only)]
use crate::{
    agreement::{and_is, is_program, on_bloop, same_is, they_agree},
    check::follows_rules,
    claims::{answers, states_push},
    grammar::one,
    language::{
        self, Bits, Functions, Program, Values, all_true, bits_in, encode,
        functions_of, is_true, states, value,
    },
    proof, soundness,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// The numbers of a layer's functions. Each takes one argument.
#[derive(Clone, Copy)]
#[verifier::external_derive]
pub struct Layer {
    /// A text's tokens: without what isn't part of the program, like comments.
    pub tokenize: u32,
    /// The tokens that a program is written as.
    pub print: u32,
    /// The program that some tokens may be for. For others, it doesn't matter.
    pub parse: u32,
    /// Whether something is a program of this layer: nothing means no, and anything else
    /// means yes.
    pub well_formed: u32,
    /// The Bloop program that a program stands for. This defines what it means.
    pub lower: u32,
    /// One program for all that only differ in what `lower` ignores, like one with
    /// other names. So this says what doesn't matter.
    pub canonicalize: u32,
    /// The canonical program for a Bloop program.
    pub lift: u32,
}

// ------------------------------------------------------- What a text says

/// The value of a function that takes one argument.
pub open spec fn run(fs: Functions, f: u32, x: Bits) -> Bits {
    language::call(fs, f as nat, x, seq![])
}

pub open spec fn is_well_formed(fs: Functions, n: Layer, program: Bits) -> bool {
    run(fs, n.well_formed, program).len() > 0
}

/// Whether a text is written like a program is, but for what `tokenize` ignores.
pub open spec fn is_text_of(fs: Functions, n: Layer, text: Bits, program: Bits) -> bool {
    &&& is_well_formed(fs, n, program)
    &&& run(fs, n.print, program) == run(fs, n.tokenize, text)
}

/// Whether a program of the layer stands for a Bloop program.
pub open spec fn stands_for(fs: Functions, n: Layer, program: Bits, bloop: Program) -> bool {
    run(fs, n.lower, program) == encode(bloop)
}

/// What a text says, in a layer that is proved right: it's written like exactly one
/// program, and that stands for this Bloop program. The others that stand for the same
/// are those with the same canonical form, which is one of them. And what is printed for
/// the program is a text of it as well.
pub open spec fn says(fs: Functions, n: Layer, text: Bits, bloop: Program) -> bool {
    exists|program: Bits| #[trigger] is_text_of(fs, n, text, program)
        && stands_for(fs, n, program, bloop)
        && only_reading(fs, n, text, program)
        && is_text_of(fs, n, run(fs, n.print, program), program)
        && same_canonical_form(fs, n, program, bloop)
        && is_well_formed(fs, n, run(fs, n.canonicalize, program))
        && stands_for(fs, n, run(fs, n.canonicalize, program), bloop)
}

pub open spec fn only_reading(fs: Functions, n: Layer, text: Bits, program: Bits) -> bool {
    forall|other: Bits| #[trigger] is_text_of(fs, n, text, other) ==> other == program
}

pub open spec fn same_canonical_form(
    fs: Functions, n: Layer, program: Bits, bloop: Program,
) -> bool {
    forall|other: Bits| #[trigger] is_well_formed(fs, n, other)
        ==> (stands_for(fs, n, other, bloop)
            <==> run(fs, n.canonicalize, other) == run(fs, n.canonicalize, program))
}

/// Whether a text is that of any program.
pub open spec fn has_reading(fs: Functions, n: Layer, text: Bits) -> bool {
    exists|program: Bits| is_text_of(fs, n, text, program)
}

/// What `parse` makes of a text.
pub open spec fn guess_for(fs: Functions, n: Layer, text: Bits) -> Bits {
    run(fs, n.parse, run(fs, n.tokenize, text))
}

/// What went wrong with a text.
#[derive(Debug, PartialEq, Eq)]
#[verifier::external_derive]
pub enum Wrong {
    /// What `parse` guessed isn't a program with this text. In a layer that is proved
    /// right, no program has it then.
    Text,
    /// What the text's program is lowered to isn't a Bloop program. This can't happen in a
    /// layer that is proved right.
    Lowered,
    /// Something else, such as that a program isn't a proof, or not of what the text
    /// states.
    Other(String),
}

/// Reads a text: gives the program that it's the text of, and the Bloop program that
/// this stands for. This needs no proofs about the layer, since it checks what it
/// guesses.
pub fn read_text(runner: &mut Runner, n: Layer, text: &[u8])
    -> (r: std::result::Result<(Vec<bool>, Vec<Command>), Wrong>)
    requires old(runner).ok(),
    ensures
        final(runner).ok(), final(runner).functions() == old(runner).functions(),
        r matches Ok((program, bloop)) ==> {
            let fs = old(runner).functions();
            &&& is_text_of(fs, n, bits_in(text@), program@)
            &&& stands_for(fs, n, program@, proof::program(bloop@))
        },
        r == Err::<(Vec<bool>, Vec<Command>), Wrong>(Wrong::Text) ==> {
            let fs = old(runner).functions();
            !is_text_of(fs, n, bits_in(text@), guess_for(fs, n, bits_in(text@)))
        },
        r == Err::<(Vec<bool>, Vec<Command>), Wrong>(Wrong::Lowered) ==> {
            let fs = old(runner).functions();
            let program = guess_for(fs, n, bits_in(text@));
            &&& is_text_of(fs, n, bits_in(text@), program)
            &&& !is_program(run(fs, n.lower, program))
        },
{
    let program = guess(runner, n, text)?;
    if runner.is_on_bloop() && n.well_formed == WELL_FORMED && n.lower == SAME {
        // Its programs are Bloop programs. So decoding this says all at once.
        proof {
            they_agree(runner.functions(), program@);
            same_is(runner.functions(), program@);
        }
        return match decode(program.as_slice()) {
            Ok(bloop) => Ok((program, bloop)),
            Err(_) => Err(Wrong::Text),
        };
    }
    let well_formed = running(runner.call(n.well_formed, copy(&program)))?;
    if well_formed.len() == 0 {
        return Err(Wrong::Text);
    }
    let bloop = running(runner.call(n.lower, copy(&program)))?;
    match decode(bloop.as_slice()) {
        Ok(bloop) => Ok((program, bloop)),
        Err(_) => Err(Wrong::Lowered),
    }
}

/// The program that `parse` gives for a text, if that is printed with the same tokens.
/// They take much memory, and are gone once this returns.
fn guess(runner: &mut Runner, n: Layer, text: &[u8]) -> (r: std::result::Result<Vec<bool>, Wrong>)
    requires old(runner).ok(),
    ensures
        final(runner).ok(), final(runner).functions() == old(runner).functions(),
        ({
            let (fs, text) = (old(runner).functions(), bits_in(text@));
            let program = guess_for(fs, n, text);
            let fits = run(fs, n.print, program) == run(fs, n.tokenize, text);
            &&& r matches Ok(p) ==> p@ == program && fits
            &&& r == Err::<Vec<bool>, Wrong>(Wrong::Text) ==> !fits
            &&& r != Err::<Vec<bool>, Wrong>(Wrong::Lowered)
        }),
{
    proof { assert(text@.subrange(0, text@.len() as int) =~= text@); }
    let tokens = running(runner.call(n.tokenize, bits_of(text, 0, text.len())))?;
    let program = running(runner.call(n.parse, copy(&tokens)))?;
    let printed = running(runner.call(n.print, copy(&program)))?;
    if !same_bits(&printed, &tokens) {
        return Err(Wrong::Text);
    }
    Ok(program)
}

fn running<T>(r: Result<T>) -> (s: std::result::Result<T, Wrong>)
    ensures
        match r {
            Ok(x) => s == Ok::<T, Wrong>(x),
            Err(why) => s == Err::<T, Wrong>(Wrong::Other(why)),
        },
{
    match r {
        Ok(x) => Ok(x),
        Err(why) => Err(Wrong::Other(why)),
    }
}

fn copy(bits: &Vec<bool>) -> (v: Vec<bool>)
    ensures v@ == bits@,
{
    let mut v: Vec<bool> = Vec::with_capacity(bits.len());
    let mut i = 0;
    let count = bits.len();
    while i < count
        invariant i <= count, count == bits@.len(), v@ == bits@.take(i as int),
        decreases count - i,
    {
        v.push(bits[i]);
        i += 1;
        proof { assert(v@ =~= bits@.take(i as int)); }
    }
    proof { assert(v@ =~= bits@); }
    v
}

fn same_bits(a: &Vec<bool>, b: &Vec<bool>) -> (same: bool)
    ensures same == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len(), a@.len() == b@.len(), forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

// ------------------------------------------- What has to be proved in Bloop

/// An equation for programs that are well-formed: `and (well_formed x) l = and
/// (well_formed x) r`.
spec fn when_well_formed(n: Layer, l: language::Term, r: language::Term)
    -> (language::Term, language::Term)
{
    let clean = one(n.well_formed, language::Term::Var(0));
    let when = |t: language::Term| language::Term::Call(AND, Box::new(clean), Box::new(t));
    (when(l), when(r))
}

/// `parse (print x) = x`
spec fn parse_undoes_print(n: Layer) -> (language::Term, language::Term) {
    let x = language::Term::Var(0);
    when_well_formed(n, one(n.parse, one(n.print, x)), x)
}

/// `tokenize (print x) = print x`
spec fn printed_is_text(n: Layer) -> (language::Term, language::Term) {
    let printed = one(n.print, language::Term::Var(0));
    when_well_formed(n, one(n.tokenize, printed), printed)
}

/// `canonicalize x = lift (lower x)`
spec fn lift_undoes_lower(n: Layer) -> (language::Term, language::Term) {
    let x = language::Term::Var(0);
    when_well_formed(n, one(n.canonicalize, x), one(n.lift, one(n.lower, x)))
}

/// `lower (canonicalize x) = lower x`
spec fn canonical_is_same(n: Layer) -> (language::Term, language::Term) {
    let x = language::Term::Var(0);
    when_well_formed(n, one(n.lower, one(n.canonicalize, x)), one(n.lower, x))
}

/// `and (well_formed (canonicalize x)) 1 = 1`
spec fn canonical_is_well_formed(n: Layer) -> (language::Term, language::Term) {
    let answer = one(n.well_formed, one(n.canonicalize, language::Term::Var(0)));
    let yes = language::Term::Bit(true, Box::new(language::Term::E));
    let is_yes = language::Term::Call(AND, Box::new(answer), Box::new(yes));
    when_well_formed(n, is_yes, yes)
}

/// `and (below (lower x)) 1 = 1`
spec fn lowered_is_program(n: Layer) -> (language::Term, language::Term) {
    let answer = one(WELL_FORMED, one(n.lower, language::Term::Var(0)));
    let yes = language::Term::Bit(true, Box::new(language::Term::E));
    let is_yes = language::Term::Call(AND, Box::new(answer), Box::new(yes));
    when_well_formed(n, is_yes, yes)
}

spec fn holds(fs: Functions, sides: (language::Term, language::Term)) -> bool {
    is_true(fs, sides.0, sides.1)
}

spec fn is_right(fs: Functions, n: Layer) -> bool {
    &&& on_bloop(fs)
    &&& holds(fs, parse_undoes_print(n)) && holds(fs, printed_is_text(n))
    &&& holds(fs, lift_undoes_lower(n))
    &&& holds(fs, canonical_is_same(n)) && holds(fs, canonical_is_well_formed(n))
    &&& holds(fs, lowered_is_program(n))
}

// -------------------------------------------------- What those equations mean

/// The value of an equation's sides for a program.
spec fn with(program: Bits) -> Values {
    |n: u32| program
}

proof fn parsing_undoes_printing(fs: Functions, n: Layer, program: Bits)
    requires is_right(fs, n), is_well_formed(fs, n, program),
    ensures run(fs, n.parse, run(fs, n.print, program)) == program,
{
    let (l, r) = parse_undoes_print(n);
    let vars = with(program);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 5);
    let well_formed = run(fs, n.well_formed, program);
    and_is(fs, well_formed, run(fs, n.parse, run(fs, n.print, program)));
    and_is(fs, well_formed, program);
}

proof fn lifting_undoes_lowering(fs: Functions, n: Layer, program: Bits)
    requires is_right(fs, n), is_well_formed(fs, n, program),
    ensures run(fs, n.canonicalize, program) == run(fs, n.lift, run(fs, n.lower, program)),
{
    let (l, r) = lift_undoes_lower(n);
    let vars = with(program);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 5);
    let well_formed = run(fs, n.well_formed, program);
    and_is(fs, well_formed, run(fs, n.canonicalize, program));
    and_is(fs, well_formed, run(fs, n.lift, run(fs, n.lower, program)));
}

proof fn canonical_stands_for_same(fs: Functions, n: Layer, program: Bits)
    requires is_right(fs, n), is_well_formed(fs, n, program),
    ensures run(fs, n.lower, run(fs, n.canonicalize, program)) == run(fs, n.lower, program),
{
    let (l, r) = canonical_is_same(n);
    let vars = with(program);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 5);
    let well_formed = run(fs, n.well_formed, program);
    and_is(fs, well_formed, run(fs, n.lower, run(fs, n.canonicalize, program)));
    and_is(fs, well_formed, run(fs, n.lower, program));
}

proof fn canonical_form_is_well_formed(fs: Functions, n: Layer, program: Bits)
    requires is_right(fs, n), is_well_formed(fs, n, program),
    ensures is_well_formed(fs, n, run(fs, n.canonicalize, program)),
{
    let (l, r) = canonical_is_well_formed(n);
    let vars = with(program);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 6);
    let well_formed = run(fs, n.well_formed, program);
    let answer = run(fs, n.well_formed, run(fs, n.canonicalize, program));
    let yes = seq![true] + Seq::<bool>::empty();
    assert(yes.len() == 1);
    and_is(fs, answer, yes);
    and_is(fs, well_formed, language::call(fs, AND as nat, answer, yes));
    and_is(fs, well_formed, yes);
}

proof fn printed_has_its_tokens(fs: Functions, n: Layer, program: Bits)
    requires is_right(fs, n), is_well_formed(fs, n, program),
    ensures is_text_of(fs, n, run(fs, n.print, program), program),
{
    let (l, r) = printed_is_text(n);
    let vars = with(program);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 5);
    let (well_formed, printed) = (run(fs, n.well_formed, program), run(fs, n.print, program));
    and_is(fs, well_formed, run(fs, n.tokenize, printed));
    and_is(fs, well_formed, printed);
}

/// What a program is lowered to is something that the decoder accepts, since that agrees
/// with Bloop's `WELL_FORMED`.
proof fn lowering_gives_program(fs: Functions, n: Layer, program: Bits)
    requires is_right(fs, n), is_well_formed(fs, n, program),
    ensures is_program(run(fs, n.lower, program)),
{
    let (l, r) = lowered_is_program(n);
    let vars = with(program);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 6);
    let well_formed = run(fs, n.well_formed, program);
    let answer = run(fs, WELL_FORMED, run(fs, n.lower, program));
    let yes = seq![true] + Seq::<bool>::empty();
    assert(yes.len() == 1);
    and_is(fs, answer, yes);
    and_is(fs, well_formed, language::call(fs, AND as nat, answer, yes));
    and_is(fs, well_formed, yes);
    they_agree(fs, run(fs, n.lower, program));
}

/// So what was read from a text is all that it says.
proof fn read_is_said(fs: Functions, n: Layer, text: Bits, program: Bits, bloop: Program)
    requires
        is_right(fs, n), is_text_of(fs, n, text, program), stands_for(fs, n, program, bloop),
    ensures says(fs, n, text, bloop),
{
    printed_has_its_tokens(fs, n, program);
    canonical_form_is_well_formed(fs, n, program);
    canonical_stands_for_same(fs, n, program);
    assert forall|other: Bits| #[trigger] is_text_of(fs, n, text, other)
        implies other == program by {
        parsing_undoes_printing(fs, n, program);
        parsing_undoes_printing(fs, n, other);
    }
    assert forall|other: Bits| #[trigger] is_well_formed(fs, n, other) implies
        (stands_for(fs, n, other, bloop)
            <==> run(fs, n.canonicalize, other) == run(fs, n.canonicalize, program)) by {
        lifting_undoes_lowering(fs, n, program);
        lifting_undoes_lowering(fs, n, other);
        canonical_stands_for_same(fs, n, program);
        canonical_stands_for_same(fs, n, other);
    }
}

// --------------------------------------------------------- Checking all that

/// `and t 1`, which is 1 exactly if t isn't empty.
fn is_yes(t: Term) -> (r: Term)
    ensures proof::term(r) == language::Term::Call(AND, Box::new(proof::term(t)),
        Box::new(language::Term::Bit(true, Box::new(language::Term::E)))),
{
    call(AND, t, after_bit(true, empty()))
}

/// Adds an equation to some claims.
fn claim(claims: &mut Vec<Command>, l: Term, r: Term)
    ensures ({
        let (before, after) = (proof::program(old(claims)@), proof::program(final(claims)@));
        &&& functions_of(after) == functions_of(before)
        &&& states(after, proof::term(l), proof::term(r))
        &&& forall|a: language::Term, b: language::Term| states(before, a, b)
            ==> #[trigger] states(after, a, b)
    }),
{
    let ghost before = proof::program(claims@);
    let c = Command::Qed(Eqn::Thm(0), l, r);
    claims.push(c);
    proof {
        let c = proof::command(c);
        assert(proof::program(claims@) =~= before.push(c));
        states_push(before, c);
        soundness::functions_push(before, c);
        assert(functions_of(before) + seq![] =~= functions_of(before));
    }
}

/// The side t of an equation that is for well-formed programs.
fn when(n: Layer, t: Term) -> (r: Term)
    ensures proof::term(r) == when_well_formed(n, proof::term(t), proof::term(t)).0,
{
    call(AND, of(n.well_formed, var(0)), t)
}

/// What has to be proved about a layer, as a program without a proof.
fn equations(n: Layer, definitions: Vec<Command>) -> (claims: Vec<Command>)
    requires on_bloop(functions_of(proof::program(definitions@))),
    ensures
        functions_of(proof::program(claims@)) == functions_of(proof::program(definitions@)),
        all_true(proof::program(claims@))
            ==> is_right(functions_of(proof::program(definitions@)), n),
{
    let mut claims = definitions;
    claim(&mut claims, when(n, of(n.parse, of(n.print, var(0)))), when(n, var(0)));
    claim(&mut claims, when(n, of(n.tokenize, of(n.print, var(0)))),
        when(n, of(n.print, var(0))));
    claim(&mut claims, when(n, of(n.canonicalize, var(0))),
        when(n, of(n.lift, of(n.lower, var(0)))));
    claim(&mut claims, when(n, of(n.lower, of(n.canonicalize, var(0)))),
        when(n, of(n.lower, var(0))));
    let answer = of(n.well_formed, of(n.canonicalize, var(0)));
    claim(&mut claims, when(n, is_yes(answer)), when(n, after_bit(true, empty())));
    let answer = of(WELL_FORMED, of(n.lower, var(0)));
    claim(&mut claims, when(n, is_yes(answer)), when(n, after_bit(true, empty())));
    proof {
        let p = proof::program(claims@);
        assert(states(p, parse_undoes_print(n).0, parse_undoes_print(n).1));
        assert(states(p, printed_is_text(n).0, printed_is_text(n).1));
        assert(states(p, lift_undoes_lower(n).0, lift_undoes_lower(n).1));
        assert(states(p, canonical_is_same(n).0, canonical_is_same(n).1));
        assert(states(p, canonical_is_well_formed(n).0, canonical_is_well_formed(n).1));
        assert(states(p, lowered_is_program(n).0, lowered_is_program(n).1));
    }
    claims
}

/// A layer whose equations are proved.
pub struct ProvedLayer {
    runner: Runner,
    layer: Layer,
}

impl ProvedLayer {
    pub closed spec fn ok(self) -> bool {
        self.runner.ok() && is_right(self.runner.functions(), self.layer)
    }

    pub closed spec fn functions(self) -> Functions {
        self.runner.functions()
    }

    pub closed spec fn layer(self) -> Layer {
        self.layer
    }

    /// The point of it all: a text has a reading exactly if there is one Bloop program that
    /// it says, and only that one. This is about texts and programs alone, whether a
    /// computer has enough time and memory to find it or not.
    pub proof fn says_one_thing(self, text: Seq<u8>)
        requires self.ok(),
        ensures
            self.has_reading(text) <==> exists|bloop: Program| #[trigger] self.says(text, bloop),
            forall|a: Program, b: Program| #[trigger] self.says(text, a) && #[trigger] self.says(text, b)
                ==> a == b,
    {
        let (fs, n, bits) = (self.functions(), self.layer(), bits_in(text));
        if self.has_reading(text) {
            let program = choose|program: Bits| is_text_of(fs, n, bits, program);
            lowering_gives_program(fs, n, program);
            let bloop = choose|p: Program| run(fs, n.lower, program) == #[trigger] encode(p)
                && proof::has_paths(p);
            read_is_said(fs, n, bits, program, bloop);
            assert(self.says(text, bloop));
        }
        assert forall|a: Program, b: Program| #[trigger] self.says(text, a)
            && #[trigger] self.says(text, b) implies a == b by {
            crate::unambiguous::unambiguous(a, b);
        }
    }

    /// Whether this is the same layer. Reading a text changes what is remembered.
    pub open spec fn same(self, before: ProvedLayer) -> bool {
        self.ok() && self.functions() == before.functions() && self.layer() == before.layer()
    }

    /// Whether a text is that of any program of this layer.
    pub open spec fn has_reading(self, text: Seq<u8>) -> bool {
        has_reading(self.functions(), self.layer(), bits_in(text))
    }

    /// What a text says in this layer.
    pub open spec fn says(self, text: Seq<u8>, bloop: Program) -> bool {
        says(self.functions(), self.layer(), bits_in(text), bloop)
    }

    /// Checks a program that proves the equations of a layer. It has to start with the
    /// layer's definitions, and those with the ones of the layer below, which is Bloop.
    pub fn new(layer: Layer, definitions: Vec<Command>, proof: Vec<Command>)
        -> (r: Result<ProvedLayer>)
        ensures r matches Ok(c) ==> c.ok() && c.layer() == layer
            && c.functions() == functions_of(proof::program(definitions@)),
    {
        if !starts_with_bloop(definitions.as_slice()) {
            return Err(error("the layer doesn't start with the definitions of the one below"));
        }
        let runner = Runner::with(definitions.as_slice(), true)?;
        let claims = equations(layer, definitions);
        check_claims(claims.as_slice(), proof)?;
        Ok(ProvedLayer { runner, layer })
    }

    /// The same for a proof in the binary format, as the bytes of a file. That is read a
    /// command at a time.
    pub fn from_bytes(layer: Layer, definitions: Vec<Command>, proof: &[u8])
        -> (r: Result<ProvedLayer>)
        ensures r matches Ok(c) ==> c.ok() && c.layer() == layer
            && c.functions() == functions_of(proof::program(definitions@)),
    {
        if !starts_with_bloop(definitions.as_slice()) {
            return Err(error("the layer doesn't start with the definitions of the one below"));
        }
        let runner = Runner::with(definitions.as_slice(), true)?;
        let claims = equations(layer, definitions);
        check_claims_in(claims.as_slice(), Packed::new(proof)?)?;
        Ok(ProvedLayer { runner, layer })
    }

    /// Reads a text, and gives the Bloop program that it stands for. If this refuses it as
    /// a text, it isn't the text of any program.
    pub fn read(&mut self, text: &[u8]) -> (r: std::result::Result<Vec<Command>, Wrong>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Ok(bloop) ==> old(self).says(text@, proof::program(bloop@)),
            r == Err::<Vec<Command>, Wrong>(Wrong::Text) ==> !old(self).has_reading(text@),
            r != Err::<Vec<Command>, Wrong>(Wrong::Lowered),
    {
        let read = read_text(&mut self.runner, self.layer, text);
        proof {
            // If it were the text of a program, that would have been the guess.
            let (fs, n, text) = (self.runner.functions(), self.layer, bits_in(text@));
            assert forall|program: Bits| #[trigger] is_text_of(fs, n, text, program)
                implies guess_for(fs, n, text) == program by {
                parsing_undoes_printing(fs, n, program);
            }
            let program = guess_for(fs, n, text);
            if is_well_formed(fs, n, program) { lowering_gives_program(fs, n, program); }
        }
        let (_program, bloop) = read?;
        proof {
            read_is_said(self.runner.functions(), self.layer, bits_in(text@), _program@,
                proof::program(bloop@));
        }
        Ok(bloop)
    }

    /// Checks a text that has its own proof: that the Bloop program that it stands for
    /// follows the rules. If this accepts it, everything that the text states is true.
    pub fn check(&mut self, text: &[u8]) -> (r: std::result::Result<(), Wrong>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r is Ok ==> exists|bloop: Program|
                #[trigger] old(self).says(text@, bloop)
                && all_true(bloop) && follows_rules(bloop),
            r == Err::<(), Wrong>(Wrong::Text) ==> !old(self).has_reading(text@),
            r != Err::<(), Wrong>(Wrong::Lowered),
    {
        let bloop = self.read(text)?;
        running(check_commands(bloop))
    }

    /// Checks that a Bloop program proves everything that a text states, whether the
    /// text has a proof or not. Gives the Bloop program that the text stands for.
    ///
    /// If this accepts them, everything that the text states is true.
    pub fn verify(&mut self, text: &[u8], proof: Vec<Command>)
        -> (r: std::result::Result<Vec<Command>, Wrong>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Ok(bloop) ==> {
                let bloop = proof::program(bloop@);
                &&& old(self).says(text@, bloop)
                &&& all_true(bloop)
                &&& proves(proof::program(proof@), bloop)
            },
            r == Err::<Vec<Command>, Wrong>(Wrong::Text) ==> !old(self).has_reading(text@),
            r != Err::<Vec<Command>, Wrong>(Wrong::Lowered),
    {
        let bloop = self.read(text)?;
        running(check_claims(bloop.as_slice(), proof))?;
        Ok(bloop)
    }

    /// The same for a proof in the binary format, as the bytes of a file.
    pub fn verify_bytes(&mut self, text: &[u8], proof: &[u8])
        -> (r: std::result::Result<Vec<Command>, Wrong>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Ok(bloop) ==> {
                let bloop = proof::program(bloop@);
                &&& old(self).says(text@, bloop)
                &&& all_true(bloop)
                &&& exists|p: Program| language::holds(proof@, #[trigger] encode(p)) && proves(p, bloop)
            },
            r == Err::<Vec<Command>, Wrong>(Wrong::Text) ==> !old(self).has_reading(text@),
            r != Err::<Vec<Command>, Wrong>(Wrong::Lowered),
    {
        let bits = running(Packed::new(proof))?;
        let bloop = self.read(text)?;
        running(check_claims_in(bloop.as_slice(), bits))?;
        Ok(bloop)
    }
}

/// What it means that a program proves everything that another one states.
pub open spec fn proves(program: Program, claims: Program) -> bool {
    answers(program, claims) && follows_rules(program)
        && soundness::valid_functions(functions_of(claims))
}

} // verus!
