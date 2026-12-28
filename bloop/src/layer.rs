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
//! text. Two equations have to be proved, in Bloop, for all programs P that are
//! well-formed:
//!
//! 1. `parse (print P) = P`, so a text can't be read in two ways.
//! 2. `canonicalize P = lift (lower P)`, so everything that a person sees matters for
//!    what the text means, but for what `canonicalize` makes the same.
//!
//! Nothing can say that `print` and `lower` are right. They define the language: a
//! program has no other meaning than the one that lowering it gives.

use crate::check::check_commands;
use crate::claims::{check_claims, said};
use crate::decode::{bits_of, decode, decode_bytes, error};
use crate::runner::Runner;
use crate::store::{Id, Store};
use crate::table::Key;
use crate::{Command, Eqn, Result, Tail, Term};
#[cfg(verus_only)]
use crate::{
    check::follows_rules,
    claims::{answers, states_push},
    eval::functions,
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
    /// Something other than nothing, for the programs of this layer.
    pub well_formed: u32,
    /// The Bloop program that a program stands for. This defines what it means.
    pub lower: u32,
    /// One program for all that only differ in what `lower` ignores, like one with
    /// other names. So this says what doesn't matter.
    pub canonicalize: u32,
    /// The canonical program for a Bloop program.
    pub lift: u32,
    /// Not of the layer, but used to say when an equation has to hold: this gives its
    /// second argument if the first isn't empty, and otherwise nothing.
    pub and: u32,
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
/// program, and that stands for this Bloop program. Any other program that stands for
/// the same has the same canonical form.
pub open spec fn says(fs: Functions, n: Layer, text: Bits, bloop: Program) -> bool {
    exists|program: Bits| #[trigger] is_text_of(fs, n, text, program)
        && stands_for(fs, n, program, bloop)
        && only_reading(fs, n, text, program)
        && same_canonical_form(fs, n, program, bloop)
}

pub open spec fn only_reading(fs: Functions, n: Layer, text: Bits, program: Bits) -> bool {
    forall|other: Bits| #[trigger] is_text_of(fs, n, text, other) ==> other == program
}

pub open spec fn same_canonical_form(
    fs: Functions, n: Layer, program: Bits, bloop: Program,
) -> bool {
    forall|other: Bits| #[trigger] stands_for(fs, n, other, bloop) && is_well_formed(fs, n, other)
        ==> run(fs, n.canonicalize, other) == run(fs, n.canonicalize, program)
}

/// What went wrong with a text.
#[derive(Debug, PartialEq, Eq)]
#[verifier::external_derive]
pub enum Wrong {
    /// It isn't the text of a program of the layer.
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
{
    proof { assert(text@.subrange(0, text@.len() as int) =~= text@); }
    let tokens = running(runner.call(n.tokenize, bits_of(text, 0, text.len())))?;
    let program = running(runner.call(n.parse, copy(&tokens)))?;
    // That was only a guess.
    let printed = running(runner.call(n.print, copy(&program)))?;
    if !same_bits(&printed, &tokens) {
        return Err(Wrong::Text);
    }
    let well_formed = running(runner.call(n.well_formed, copy(&program)))?;
    if well_formed.len() == 0 {
        return Err(Wrong::Text);
    }
    let bloop = running(runner.call(n.lower, copy(&program)))?;
    let bloop = running(decode(bloop.as_slice()))?;
    Ok((program, bloop))
}

fn running<T>(r: Result<T>) -> (s: std::result::Result<T, Wrong>)
    ensures
        r matches Ok(x) ==> s == Ok::<T, Wrong>(x),
        r is Err ==> s is Err,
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
    ensures same ==> a@ == b@,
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
    let when = |t: language::Term| language::Term::Call(n.and, Box::new(clean), Box::new(t));
    (when(l), when(r))
}

/// `parse (print x) = x`
spec fn parse_undoes_print(n: Layer) -> (language::Term, language::Term) {
    let x = language::Term::Var(0);
    when_well_formed(n, one(n.parse, one(n.print, x)), x)
}

/// `canonicalize x = lift (lower x)`
spec fn lift_undoes_lower(n: Layer) -> (language::Term, language::Term) {
    let x = language::Term::Var(0);
    when_well_formed(n, one(n.canonicalize, x), one(n.lift, one(n.lower, x)))
}

/// Whether `and` is defined as it should be.
spec fn and_ok(fs: Functions, n: Layer) -> bool {
    let (e, second) = (language::Term::E, language::Term::Var(1));
    n.and < fs.len() && fs[n.and as int] == (Definition { base: e, step0: second, step1: second })
}

spec fn holds(fs: Functions, sides: (language::Term, language::Term)) -> bool {
    is_true(fs, sides.0, sides.1)
}

spec fn is_right(fs: Functions, n: Layer) -> bool {
    and_ok(fs, n) && holds(fs, parse_undoes_print(n)) && holds(fs, lift_undoes_lower(n))
}

// -------------------------------------------------- What those equations mean

proof fn and_is(fs: Functions, n: Layer, x: Bits, y: Bits)
    requires and_ok(fs, n),
    ensures call(fs, n.and as nat, x, y) == if x.len() == 0 { seq![] } else { y },
{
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
    and_is(fs, n, well_formed, run(fs, n.parse, run(fs, n.print, program)));
    and_is(fs, n, well_formed, program);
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
    and_is(fs, n, well_formed, run(fs, n.canonicalize, program));
    and_is(fs, n, well_formed, run(fs, n.lift, run(fs, n.lower, program)));
}

/// So what was read from a text is all that it says.
proof fn read_is_said(fs: Functions, n: Layer, text: Bits, program: Bits, bloop: Program)
    requires
        is_right(fs, n), is_text_of(fs, n, text, program), stands_for(fs, n, program, bloop),
    ensures says(fs, n, text, bloop),
{
    assert forall|other: Bits| #[trigger] is_text_of(fs, n, text, other)
        implies other == program by {
        parsing_undoes_printing(fs, n, program);
        parsing_undoes_printing(fs, n, other);
    }
    assert forall|other: Bits| #[trigger] stands_for(fs, n, other, bloop)
        && is_well_formed(fs, n, other)
        implies run(fs, n.canonicalize, other) == run(fs, n.canonicalize, program) by {
        lifting_undoes_lowering(fs, n, program);
        lifting_undoes_lowering(fs, n, other);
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

/// Adds an equation for well-formed programs to some claims.
fn claim(claims: &mut Vec<Command>, n: Layer, l: Term, r: Term)
    ensures ({
        let (before, after) = (proof::program(old(claims)@), proof::program(final(claims)@));
        let sides = when_well_formed(n, proof::term(l), proof::term(r));
        &&& functions_of(after) == functions_of(before)
        &&& states(after, sides.0, sides.1)
        &&& forall|a: language::Term, b: language::Term| states(before, a, b)
            ==> #[trigger] states(after, a, b)
    }),
{
    let ghost before = proof::program(claims@);
    let l = call_of(n.and, of(n.well_formed, var(0)), l);
    let r = call_of(n.and, of(n.well_formed, var(0)), r);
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

/// Makes sure that `and` is defined as it should be.
fn has_and(definitions: &[Command], n: Layer) -> (r: Result<()>)
    ensures r is Ok ==> and_ok(functions_of(proof::program(definitions@)), n),
{
    let mut store = Store::new();
    let said = said(&mut store, definitions);
    let ghost (first, fs) = (store, functions_of(proof::program(definitions@)));
    if n.and as usize >= said.functions.len() {
        return Err(error("a function of the layer isn't defined"));
    }
    if is_defined(&mut store, said.functions[n.and as usize], empty(), var(1), var(1)) {
        proof { assert(fs[n.and as int] == functions(first, said.functions@)[n.and as int]); }
        Ok(())
    } else {
        Err(error("`and` is defined differently"))
    }
}

/// Whether a function has these bodies.
fn is_defined(store: &mut Store, d: [Id; 3], base: Term, step0: Term, step1: Term) -> (r: bool)
    requires old(store).ok(), old(store).has(d[0]), old(store).has(d[1]), old(store).has(d[2]),
    ensures
        r ==> old(store).at(d[0]) == proof::term(base) && old(store).at(d[1]) == proof::term(step0)
            && old(store).at(d[2]) == proof::term(step1),
{
    let ghost first = *store;
    let a = store.add(&base);
    let ghost second = *store;
    let b = store.add(&step0);
    let ghost third = *store;
    let c = store.add(&step1);
    proof {
        third.still(second, a);
        store.still(third, a);
        store.still(third, b);
        third.grew_twice(second, first);
        store.grew_twice(third, first);
        store.still(first, d[0]);
        store.still(first, d[1]);
        store.still(first, d[2]);
    }
    a.same(&d[0]) && b.same(&d[1]) && c.same(&d[2])
}

/// A layer whose two equations are proved.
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

    /// Checks a program that proves the two equations of a layer. It has to start
    /// with the layer's definitions.
    pub fn new(layer: Layer, definitions: Vec<Command>, proof: Vec<Command>)
        -> (r: Result<ProvedLayer>)
        ensures r matches Ok(c) ==> c.ok() && c.layer() == layer
            && c.functions() == functions_of(proof::program(definitions@)),
    {
        let n = layer;
        has_and(definitions.as_slice(), n)?;
        let runner = Runner::new(definitions.as_slice())?;
        let mut claims = definitions;
        claim(&mut claims, n, of(n.parse, of(n.print, var(0))), var(0));
        claim(&mut claims, n, of(n.canonicalize, var(0)), of(n.lift, of(n.lower, var(0))));
        check_claims(claims.as_slice(), proof)?;
        proof {
            let p = proof::program(claims@);
            assert(states(p, parse_undoes_print(n).0, parse_undoes_print(n).1));
            assert(states(p, lift_undoes_lower(n).0, lift_undoes_lower(n).1));
        }
        Ok(ProvedLayer { runner, layer })
    }

    /// Reads a text, and gives the Bloop program that it stands for.
    pub fn read(&mut self, text: &[u8]) -> (r: std::result::Result<Vec<Command>, Wrong>)
        requires old(self).ok(),
        ensures
            final(self).same(*old(self)),
            r matches Ok(bloop) ==> says(
                old(self).functions(), old(self).layer(), bits_in(text@), proof::program(bloop@)),
    {
        let (_program, bloop) = read_text(&mut self.runner, self.layer, text)?;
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
                #[trigger] says(old(self).functions(), old(self).layer(), bits_in(text@), bloop)
                && all_true(bloop) && follows_rules(bloop),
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
                &&& says(old(self).functions(), old(self).layer(), bits_in(text@), bloop)
                &&& all_true(bloop)
                &&& proves(proof::program(proof@), bloop)
            },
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
                &&& says(old(self).functions(), old(self).layer(), bits_in(text@), bloop)
                &&& all_true(bloop)
                &&& exists|p: Program| language::holds(proof@, #[trigger] encode(p)) && proves(p, bloop)
            },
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
