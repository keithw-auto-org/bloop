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
//! text. Five equations have to be proved, in Bloop. All are only for programs P that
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
//!
//! The third and fourth together say that programs have the same canonical form exactly
//! if they are lowered to the same.
//!
//! No equation is about texts in general. What there is to say about them follows from
//! the first one. If a text is that of some program, then `parse` finds that program. So
//! if a text is refused for not being one, there is no program that it's the text of.
//!
//! Two things aren't promised. What a program is lowered to may not be a whole Bloop
//! program, and then its text is refused for that. And here, a text is any string of
//! bits. That has to be whole bytes to be in a file, which a layer could forget.
//!
//! Every layer's definitions start with the same two functions, `basics`: `and`, which
//! the equations use to say when they have to hold, and `same`, which gives its
//! argument. A layer uses that where there is nothing to do.
//!
//! Nothing can say that `print` and `lower` are right. They define the language: a
//! program has no other meaning than the one that lowering it gives.

use crate::check::check_commands;
use crate::claims::{check_claims, has_answers};
use crate::decode::{bits_of, decode, decode_bytes, error};
use crate::runner::Runner;
use crate::{Command, Eqn, Result, Tail, Term};
#[cfg(verus_only)]
use crate::{
    check::follows_rules,
    claims::{answers, states_push},
    language::{
        self, Bits, Definition, Functions, Program, Values, all_true, bits_in, call, encode,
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

/// The number of `and` in every layer: it gives its second argument if the first isn't
/// empty, and otherwise nothing.
pub const AND: u32 = 0;

/// The number of `same` in every layer: it gives its first argument.
pub const SAME: u32 = 1;

/// The definitions of those two.
pub fn basics() -> (definitions: Vec<Command>)
    ensures functions_of(proof::program(definitions@)) == basic_functions(),
{
    let mut definitions = Vec::new();
    definitions.push(Command::Define([empty(), var(1), var(1)]));
    definitions.push(Command::Define([empty(), after_bit(false), after_bit(true)]));
    proof {
        let all = proof::program(definitions@);
        let rest = all.drop_first();
        assert(rest.drop_first() =~= seq![]);
        assert(functions_of(rest.drop_first()) =~= seq![]);
        assert(all[0] == proof::command(definitions@[0]));
        assert(rest[0] == proof::command(definitions@[1]));
        assert(functions_of(rest) =~= seq![basic_functions()[1]]);
        assert(functions_of(all) =~= seq![basic_functions()[0]] + functions_of(rest));
        assert(functions_of(all) =~= basic_functions());
    }
    definitions
}

pub open spec fn basic_functions() -> Functions {
    let (e, second) = (language::Term::E, language::Term::Var(1));
    let after = |b: bool| language::Term::Bit(b, Box::new(language::Term::Var(0)));
    seq![
        Definition { base: e, step0: second, step1: second },
        Definition { base: e, step0: after(false), step1: after(true) },
    ]
}

// ------------------------------------------------------- What a text says

/// The value of a function that takes one argument.
pub open spec fn run(fs: Functions, f: u32, x: Bits) -> Bits {
    call(fs, f as nat, x, seq![])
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
{
    let program = guess(runner, n, text)?;
    let well_formed = running(runner.call(n.well_formed, copy(&program)))?;
    if well_formed.len() == 0 {
        return Err(Wrong::Text);
    }
    let bloop = running(runner.call(n.lower, copy(&program)))?;
    let bloop = running(decode(bloop.as_slice()))?;
    Ok((program, bloop))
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

spec fn one(f: u32, x: language::Term) -> language::Term {
    language::Term::Call(f, Box::new(x), Box::new(language::Term::E))
}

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

/// Whether the functions start with the two basic ones.
spec fn has_basics(fs: Functions) -> bool {
    crate::unfolding::has_more(fs, basic_functions())
}

spec fn holds(fs: Functions, sides: (language::Term, language::Term)) -> bool {
    is_true(fs, sides.0, sides.1)
}

spec fn is_right(fs: Functions, n: Layer) -> bool {
    &&& has_basics(fs)
    &&& holds(fs, parse_undoes_print(n)) && holds(fs, printed_is_text(n))
    &&& holds(fs, lift_undoes_lower(n))
    &&& holds(fs, canonical_is_same(n)) && holds(fs, canonical_is_well_formed(n))
}

// -------------------------------------------------- What those equations mean

proof fn and_is(fs: Functions, x: Bits, y: Bits)
    requires has_basics(fs),
    ensures call(fs, AND as nat, x, y) == if x.len() == 0 { seq![] } else { y },
{
    assert(fs.take(basic_functions().len() as int)[0] == fs[0]);
}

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
    and_is(fs, well_formed, call(fs, AND as nat, answer, yes));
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

fn call_of(f: u32, a: Term, b: Term) -> (t: Term)
    ensures proof::term(t)
        == language::Term::Call(f, Box::new(proof::term(a)), Box::new(proof::term(b))),
{
    Term { bits: Vec::new(), tail: Tail::Call(f, Box::new(a), Box::new(b)) }
}

fn empty() -> (t: Term)
    ensures proof::term(t) == language::Term::E,
{
    Term { bits: Vec::new(), tail: Tail::E }
}

fn var(x: u32) -> (t: Term)
    ensures proof::term(t) == language::Term::Var(x),
{
    Term { bits: Vec::new(), tail: Tail::Var(x) }
}

/// The term `fN x e`.
fn of(f: u32, x: Term) -> (t: Term)
    ensures proof::term(t) == one(f, proof::term(x)),
{
    call_of(f, x, empty())
}

/// The bit b, and then v0.
fn after_bit(b: bool) -> (t: Term)
    ensures proof::term(t) == language::Term::Bit(b, Box::new(language::Term::Var(0))),
{
    let mut bits: Vec<bool> = Vec::new();
    bits.push(b);
    proof {
        assert(bits@.drop_first() =~= seq![]);
        reveal_with_fuel(proof::with_bits, 2);
    }
    Term { bits, tail: Tail::Var(0) }
}

/// The string with one bit, a 1.
fn yes() -> (t: Term)
    ensures proof::term(t) == language::Term::Bit(true, Box::new(language::Term::E)),
{
    let mut bits: Vec<bool> = Vec::new();
    bits.push(true);
    proof {
        assert(bits@.drop_first() =~= seq![]);
        reveal_with_fuel(proof::with_bits, 2);
    }
    Term { bits, tail: Tail::E }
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
    call_of(AND, of(n.well_formed, var(0)), t)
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

    /// Whether this is the same layer. Reading a text changes what is remembered.
    pub open spec fn same(self, before: ProvedLayer) -> bool {
        self.ok() && self.functions() == before.functions() && self.layer() == before.layer()
    }

    /// Whether a text is that of any program of this layer. Even then, `read` may refuse
    /// it, if the program isn't lowered to a whole Bloop program.
    pub open spec fn has_reading(self, text: Seq<u8>) -> bool {
        has_reading(self.functions(), self.layer(), bits_in(text))
    }

    /// What a text says in this layer.
    pub open spec fn says(self, text: Seq<u8>, bloop: Program) -> bool {
        says(self.functions(), self.layer(), bits_in(text), bloop)
    }

    /// Checks a program that proves the equations of a layer. It has to start with the
    /// layer's definitions, and those with `basics`.
    pub fn new(layer: Layer, definitions: Vec<Command>, proof: Vec<Command>)
        -> (r: Result<ProvedLayer>)
        ensures r matches Ok(c) ==> c.ok() && c.layer() == layer
            && c.functions() == functions_of(proof::program(definitions@)),
    {
        let n = layer;
        if has_answers(basics().as_slice(), &definitions).is_err() {
            return Err(error("the layer doesn't start with the basic functions"));
        }
        let runner = Runner::new(definitions.as_slice())?;
        let mut claims = definitions;
        claim(&mut claims, when(n, of(n.parse, of(n.print, var(0)))), when(n, var(0)));
        claim(&mut claims, when(n, of(n.tokenize, of(n.print, var(0)))),
            when(n, of(n.print, var(0))));
        claim(&mut claims, when(n, of(n.canonicalize, var(0))),
            when(n, of(n.lift, of(n.lower, var(0)))));
        claim(&mut claims, when(n, of(n.lower, of(n.canonicalize, var(0)))),
            when(n, of(n.lower, var(0))));
        let answer = of(n.well_formed, of(n.canonicalize, var(0)));
        claim(&mut claims, when(n, call_of(AND, answer, yes())), when(n, yes()));
        check_claims(claims.as_slice(), proof)?;
        proof {
            let p = proof::program(claims@);
            assert(states(p, parse_undoes_print(n).0, parse_undoes_print(n).1));
            assert(states(p, printed_is_text(n).0, printed_is_text(n).1));
            assert(states(p, lift_undoes_lower(n).0, lift_undoes_lower(n).1));
            assert(states(p, canonical_is_same(n).0, canonical_is_same(n).1));
            assert(states(p, canonical_is_well_formed(n).0, canonical_is_well_formed(n).1));
        }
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
    {
        let read = read_text(&mut self.runner, self.layer, text);
        proof {
            // If it were the text of a program, that would have been the guess.
            let (fs, n, text) = (self.runner.functions(), self.layer, bits_in(text@));
            assert forall|program: Bits| #[trigger] is_text_of(fs, n, text, program)
                implies guess_for(fs, n, text) == program by {
                parsing_undoes_printing(fs, n, program);
            }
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
    {
        let proof = running(decode_bytes(proof))?;
        self.verify(text, proof)
    }
}

/// What it means that a program proves everything that another one states.
pub open spec fn proves(program: Program, claims: Program) -> bool {
    answers(program, claims) && follows_rules(program)
        && soundness::valid_functions(functions_of(claims))
}

} // verus!
