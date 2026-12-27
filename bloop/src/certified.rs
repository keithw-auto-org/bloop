//! Layers for text whose functions have been proved right, in Bloop.
//!
//! `verify_source` promises that every claim is true, and that the claims are what
//! a layer's `parse` and `meaning` give for a source. But are those the claims
//! that a person sees in the source? For canonical ASCII, that is proved in
//! Bloop, by certificates. This checks the certificates, works out what the
//! equations that they state mean, and promises something about the text itself.

use crate::claims::{check_claims, has_answers, said};
use crate::decode::{decode_bytes, error};
use crate::layer::{Runner, Wrong, read_source};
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
    layer::{joins, means, means_in_parts, parses, parses_in_parts, says},
    proof,
    soundness,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// The numbers of a layer's functions, and of some that the equations about them
/// use.
#[derive(Clone, Copy)]
#[verifier::external_derive]
pub struct Layer {
    /// A string without its first bit.
    pub tail: u32,
    pub append: u32,
    /// Its second argument if the first isn't empty, and otherwise nothing.
    pub and: u32,
    /// Gives 1 if a text has no zero byte, and otherwise nothing.
    pub nul_free: u32,
    pub print: u32,
    pub parse: u32,
    pub meaning: u32,
    /// The text of what a program claims, by a rule for the program's text.
    pub filter: u32,
}

/// Whether a text, printed for a program, has no zero byte. Then it's the text
/// of that program only.
pub open spec fn is_clean(fs: Functions, layer: Layer, text: Bits) -> bool {
    call(fs, layer.nul_free as nat, text, seq![]).len() > 0
}

/// Whether a program is printed as this text, without a zero byte.
pub open spec fn is_text_of(fs: Functions, layer: Layer, text: Bits, program: Program) -> bool {
    &&& call(fs, layer.print as nat, encode(program), seq![]) == text
    &&& is_clean(fs, layer, text)
}

/// Whether some claims are the ones that a person sees in a source.
///
/// The source is the text of some program, and the text of the claims is what the
/// filter makes of the source. This says nothing about parsing, or about what
/// `meaning` does with a program's bits.
pub open spec fn shows(fs: Functions, layer: Layer, source: Bits, claims: Program) -> bool {
    &&& exists|program: Program| #[trigger] is_text_of(fs, layer, source, program)
    &&& is_text_of(fs, layer, call(fs, layer.filter as nat, source, seq![]), claims)
}

// ------------------------------------------- What has to be proved in Bloop

spec fn one(f: u32, x: language::Term) -> language::Term {
    language::Term::Call(f, Box::new(x), Box::new(language::Term::E))
}

spec fn two(f: u32, x: language::Term, y: language::Term) -> language::Term {
    language::Term::Call(f, Box::new(x), Box::new(y))
}

spec fn v0() -> language::Term {
    language::Term::Var(0)
}

spec fn v1() -> language::Term {
    language::Term::Var(1)
}

/// `parse (print x) = and (nul_free (print x)) 1.x`
spec fn complete(n: Layer) -> (language::Term, language::Term) {
    let text = one(n.print, v0());
    (one(n.parse, text), two(n.and, one(n.nul_free, text), language::Term::Bit(true, Box::new(v0()))))
}

/// `and (parse t) (print (tail (parse t))) = and (parse t) t`
spec fn sound(n: Layer) -> (language::Term, language::Term) {
    let parsed = one(n.parse, v0());
    (two(n.and, parsed, one(n.print, one(n.tail, parsed))), two(n.and, parsed, v0()))
}

/// `parse (s t)` is `parse s` and then `tail (parse t)`, if both succeed.
spec fn parse_joining(n: Layer) -> (language::Term, language::Term) {
    let (s, t) = (one(n.parse, v0()), one(n.parse, v1()));
    let when = |u: language::Term| two(n.and, s, two(n.and, t, u));
    (when(one(n.parse, two(n.append, v0(), v1()))), when(two(n.append, s, one(n.tail, t))))
}

/// `and (nul_free (print x)) (print (meaning x)) = and (nul_free (print x)) (filter
/// (print x))`
spec fn rule(n: Layer) -> (language::Term, language::Term) {
    let text = one(n.print, v0());
    let when = |u: language::Term| two(n.and, one(n.nul_free, text), u);
    (when(one(n.print, one(n.meaning, v0()))), when(one(n.filter, text)))
}

/// `and (nul_free (print x)) (nul_free (print (meaning x))) = nul_free (print x)`
spec fn stays_clean(n: Layer) -> (language::Term, language::Term) {
    let clean = one(n.nul_free, one(n.print, v0()));
    (two(n.and, clean, one(n.nul_free, one(n.print, one(n.meaning, v0())))), clean)
}

/// `meaning (x y)` is `meaning x` and then `meaning y`, if x is what some text is
/// parsed as.
spec fn meaning_joining(n: Layer) -> (language::Term, language::Term) {
    let parsed = one(n.parse, v0());
    let x = one(n.tail, parsed);
    (
        two(n.and, parsed, one(n.meaning, two(n.append, x, v1()))),
        two(n.and, parsed, two(n.append, one(n.meaning, x), one(n.meaning, v1()))),
    )
}

spec fn holds(fs: Functions, sides: (language::Term, language::Term)) -> bool {
    is_true(fs, sides.0, sides.1)
}

/// Whether these three are defined as they should be.
spec fn helpers_ok(fs: Functions, n: Layer) -> bool {
    let (e, zero, one_) = (language::Term::E, |t| language::Term::Bit(false, Box::new(t)),
        |t| language::Term::Bit(true, Box::new(t)));
    let next = two(n.append, v0(), v1());
    &&& n.tail < fs.len() && fs[n.tail as int] == (Definition { base: e, step0: v0(), step1: v0() })
    &&& n.and < fs.len() && fs[n.and as int] == (Definition { base: e, step0: v1(), step1: v1() })
    &&& n.append < fs.len()
        && fs[n.append as int] == (Definition { base: v1(), step0: zero(next), step1: one_(next) })
}

spec fn is_right(fs: Functions, n: Layer) -> bool {
    &&& helpers_ok(fs, n)
    &&& holds(fs, complete(n)) && holds(fs, sound(n)) && holds(fs, parse_joining(n))
    &&& holds(fs, rule(n)) && holds(fs, stays_clean(n)) && holds(fs, meaning_joining(n))
}

// -------------------------------------------------- What those equations mean

proof fn tail_is(fs: Functions, n: Layer, x: Bits)
    requires helpers_ok(fs, n),
    ensures call(fs, n.tail as nat, x, seq![]) == if x.len() == 0 { seq![] } else { x.drop_first() },
{
}

proof fn and_is(fs: Functions, n: Layer, x: Bits, y: Bits)
    requires helpers_ok(fs, n),
    ensures call(fs, n.and as nat, x, y) == if x.len() == 0 { seq![] } else { y },
{
}

proof fn append_is(fs: Functions, n: Layer, x: Bits, y: Bits)
    requires helpers_ok(fs, n),
    ensures call(fs, n.append as nat, x, y) == x + y,
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        append_is(fs, n, x.drop_first(), y);
        let (f, next) = (n.append as nat, two(n.append, v0(), v1()));
        let step = language::Term::Bit(x[0], Box::new(next));
        assert(fs[f as int].step0 == language::Term::Bit(false, Box::new(next)));
        assert(fs[f as int].step1 == language::Term::Bit(true, Box::new(next)));
        assert(language::body(fs, f, x, y, v1()) == y);
        assert(language::body(fs, f, x, y, next) == call(fs, f, x.drop_first(), y));
        assert(language::body(fs, f, x, y, step) == seq![x[0]] + call(fs, f, x.drop_first(), y));
        assert(call(fs, f, x, y) == language::body(fs, f, x, y, step));
        assert(x + y =~= seq![x[0]] + (x.drop_first() + y));
    }
}

/// The value of an equation's sides for two strings.
spec fn values(a: Bits, b: Bits) -> Values {
    |n: u32| if n == 0 { a } else { b }
}

/// If a text is parsed, it's the text of that program.
proof fn parsed_is_text(fs: Functions, n: Layer, text: Bits, program: Program)
    requires is_right(fs, n), parses(fs, n.parse, text, program),
    ensures is_text_of(fs, n, text, program),
{
    let bits = encode(program);
    let parsed = call(fs, n.parse as nat, text, seq![]);
    let printed = call(fs, n.print as nat, bits, seq![]);
    assert(parsed.len() > 0 && parsed.drop_first() =~= bits);
    // Printing the program gives the text.
    let vars = values(text, seq![]);
    let (l, r) = sound(n);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 5);
    tail_is(fs, n, parsed);
    and_is(fs, n, parsed, printed);
    and_is(fs, n, parsed, text);
    assert(printed == text);
    // And parsing what is printed only works if that has no zero byte.
    let vars = values(bits, seq![]);
    let (l, r) = complete(n);
    assert(value(fs, l, vars) == value(fs, r, vars));
    and_is(fs, n, call(fs, n.nul_free as nat, text, seq![]), seq![true] + bits);
}

/// What a program claims has the text that the filter gives.
proof fn meaning_is_filter(fs: Functions, n: Layer, text: Bits, program: Program, claims: Program)
    requires is_right(fs, n), is_text_of(fs, n, text, program), means(fs, n.meaning, program, claims),
    ensures is_text_of(fs, n, call(fs, n.filter as nat, text, seq![]), claims),
{
    let vars = values(encode(program), seq![]);
    let clean = call(fs, n.nul_free as nat, text, seq![]);
    let printed = call(fs, n.print as nat, encode(claims), seq![]);
    reveal_with_fuel(value, 6);
    let (l, r) = rule(n);
    assert(value(fs, l, vars) == value(fs, r, vars));
    and_is(fs, n, clean, printed);
    and_is(fs, n, clean, call(fs, n.filter as nat, text, seq![]));
    // That has no zero byte either.
    let (l, r) = stays_clean(n);
    assert(value(fs, l, vars) == value(fs, r, vars));
    and_is(fs, n, clean, call(fs, n.nul_free as nat, printed, seq![]));
}

/// A text without a zero byte is the text of only one program.
proof fn text_of_one(fs: Functions, n: Layer, text: Bits, p: Program, q: Program)
    requires is_right(fs, n), is_text_of(fs, n, text, p), is_text_of(fs, n, text, q),
    ensures p == q,
{
    text_is_parsed(fs, n, text, p);
    text_is_parsed(fs, n, text, q);
    let (x, y) = (seq![true] + encode(p), seq![true] + encode(q));
    assert(x.drop_first() =~= encode(p) && y.drop_first() =~= encode(q));
    crate::unambiguous::unambiguous(p, q);
}

/// Parsing the text of a program gives the program.
proof fn text_is_parsed(fs: Functions, n: Layer, text: Bits, p: Program)
    requires is_right(fs, n), is_text_of(fs, n, text, p),
    ensures parses(fs, n.parse, text, p),
{
    let vars = values(encode(p), seq![]);
    let (l, r) = complete(n);
    assert(value(fs, l, vars) == value(fs, r, vars));
    reveal_with_fuel(value, 5);
    and_is(fs, n, call(fs, n.nul_free as nat, text, seq![]), seq![true] + encode(p));
}

/// So only one program has the text of a source's claims. This needn't say that the
/// text has no zero byte, since it's known of the claims, and it's the same text.
proof fn shows_only_these(fs: Functions, n: Layer, source: Bits, claims: Program)
    requires is_right(fs, n), shows(fs, n, source, claims),
    ensures only_these(fs, n, source, claims),
{
    let text = call(fs, n.filter as nat, source, seq![]);
    assert forall|other: Program| #[trigger] call(fs, n.print as nat, encode(other), seq![]) == text
        <==> other == claims by {
        if call(fs, n.print as nat, encode(other), seq![]) == text {
            text_of_one(fs, n, text, other, claims);
        }
    }
}

/// A source can be read a part at a time.
proof fn it_joins(fs: Functions, n: Layer)
    requires is_right(fs, n),
    ensures joins(fs, n.parse, n.meaning),
{
    let parse = |t: Bits| call(fs, n.parse as nat, t, seq![]);
    let meaning = |x: Bits| call(fs, n.meaning as nat, x, seq![]);
    assert forall|a: Bits, b: Bits, p: Bits, q: Bits|
        #[trigger] parses_in_parts(fs, n.parse, a, b, p, q) by {
        if parse(a) == seq![true] + p && parse(b) == seq![true] + q {
            let vars = values(a, b);
            let (l, r) = parse_joining(n);
            assert(value(fs, l, vars) == value(fs, r, vars));
            reveal_with_fuel(value, 6);
            append_is(fs, n, a, b);
            tail_is(fs, n, parse(b));
            assert(parse(b).drop_first() =~= q);
            append_is(fs, n, parse(a), q);
            let (s, t) = (parse(a + b), parse(a) + q);
            and_is(fs, n, parse(b), s);
            and_is(fs, n, parse(b), t);
            and_is(fs, n, parse(a), s);
            and_is(fs, n, parse(a), t);
        }
    }
    assert forall|a: Bits, p: Bits, q: Bits|
        #[trigger] means_in_parts(fs, n.parse, n.meaning, a, p, q) by {
        if parse(a) == seq![true] + p {
            let vars = values(a, q);
            let (l, r) = meaning_joining(n);
            assert(value(fs, l, vars) == value(fs, r, vars));
            reveal_with_fuel(value, 6);
            tail_is(fs, n, parse(a));
            assert(parse(a).drop_first() =~= p);
            append_is(fs, n, p, q);
            append_is(fs, n, meaning(p), meaning(q));
            and_is(fs, n, parse(a), meaning(p + q));
            and_is(fs, n, parse(a), meaning(p) + meaning(q));
        }
    }
}

// --------------------------------------------------------- Checking all that

fn call_of(f: u32, a: Term, b: Term) -> (t: Term)
    ensures proof::term(t) == two(f, proof::term(a), proof::term(b)),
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

fn bit_then(b: bool, t: Term) -> (r: Term)
    requires t.bits@.len() == 0,
    ensures proof::term(r) == language::Term::Bit(b, Box::new(proof::term(t))),
{
    let mut t = t;
    let ghost before = t;
    t.bits.push(b);
    proof {
        assert(t.bits@.drop_first() =~= seq![]);
        assert(before.bits@ =~= seq![]);
        reveal_with_fuel(proof::with_bits, 2);
    }
    t
}

fn states_that(l: Term, r: Term) -> (c: Command)
    ensures proof::command(c) matches language::Command::Qed(_, a, b)
        && a == proof::term(l) && b == proof::term(r),
{
    Command::Qed(Eqn::Thm(0), l, r)
}

/// Adds a statement to some claims.
fn claim(claims: &mut Vec<Command>, l: Term, r: Term)
    ensures
        functions_of(proof::program(final(claims)@)) == functions_of(proof::program(old(claims)@)),
        states(proof::program(final(claims)@), proof::term(l), proof::term(r)),
        forall|a: language::Term, b: language::Term| states(proof::program(old(claims)@), a, b)
            ==> #[trigger] states(proof::program(final(claims)@), a, b),
{
    let ghost before = proof::program(claims@);
    let c = states_that(l, r);
    claims.push(c);
    proof {
        let c = proof::command(c);
        assert(proof::program(claims@) =~= before.push(c));
        states_push(before, c);
        soundness::functions_push(before, c);
        assert(functions_of(before) + seq![] =~= functions_of(before));
    }
}

/// Makes sure that the three helpers are defined as they should be.
fn has_helpers(definitions: &[Command], n: Layer) -> (r: Result<()>)
    ensures r is Ok ==> helpers_ok(functions_of(proof::program(definitions@)), n),
{
    let mut store = Store::new();
    let said = said(&mut store, definitions);
    let ghost (first, fs) = (store, functions_of(proof::program(definitions@)));
    let count = said.functions.len();
    if n.tail as usize >= count || n.and as usize >= count || n.append as usize >= count {
        return Err(error("a function of the layer isn't defined"));
    }
    let next = || -> (t: Term) ensures proof::term(t) == two(n.append, v0(), v1()), t.bits@.len() == 0 {
        call_of(n.append, var(0), var(1))
    };
    let tail = is_defined(&mut store, said.functions[n.tail as usize], empty(), var(0), var(0));
    let ghost second = store;
    proof { said_still(said.functions@, first, second); }
    let and = is_defined(&mut store, said.functions[n.and as usize], empty(), var(1), var(1));
    let ghost third = store;
    proof {
        store.grew_twice(second, first);
        said_still(said.functions@, first, third);
    }
    let append = is_defined(
        &mut store, said.functions[n.append as usize], var(1), bit_then(false, next()),
        bit_then(true, next()),
    );
    if tail && and && append {
        proof {
            assert(fs[n.tail as int] == functions(first, said.functions@)[n.tail as int]);
            assert(fs[n.and as int] == functions(first, said.functions@)[n.and as int]);
            assert(fs[n.append as int] == functions(first, said.functions@)[n.append as int]);
        }
        Ok(())
    } else {
        Err(error("a helper of the layer is defined differently"))
    }
}

/// Definitions still mean the same in a store that has grown.
proof fn said_still(defs: Seq<[Id; 3]>, before: Store, now: Store)
    requires
        now.grew(before),
        forall|k: int| 0 <= k < defs.len() ==> {
            let d = #[trigger] defs[k];
            before.has(d[0]) && before.has(d[1]) && before.has(d[2])
        },
    ensures
        forall|k: int| 0 <= k < defs.len() ==> {
            let d = #[trigger] defs[k];
            &&& now.has(d[0]) && now.has(d[1]) && now.has(d[2])
            &&& now.at(d[0]) == before.at(d[0]) && now.at(d[1]) == before.at(d[1])
            &&& now.at(d[2]) == before.at(d[2])
        },
{
    assert forall|k: int| 0 <= k < defs.len() implies {
        let d = #[trigger] defs[k];
        &&& now.has(d[0]) && now.has(d[1]) && now.has(d[2])
        &&& now.at(d[0]) == before.at(d[0]) && now.at(d[1]) == before.at(d[1])
        &&& now.at(d[2]) == before.at(d[2])
    } by {
        let d = defs[k];
        now.still(before, d[0]);
        now.still(before, d[1]);
        now.still(before, d[2]);
    }
}

/// Whether a function has these bodies.
fn is_defined(store: &mut Store, d: [Id; 3], base: Term, step0: Term, step1: Term) -> (r: bool)
    requires old(store).ok(), old(store).has(d[0]), old(store).has(d[1]), old(store).has(d[2]),
    ensures
        final(store).ok(), final(store).grew(*old(store)),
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

/// What went wrong with two texts, a source and a program.
#[derive(Debug, PartialEq, Eq)]
#[verifier::external_derive]
pub enum VerifyError {
    /// The parser doesn't accept this line of the source. The first is 0.
    SourceLine(usize),
    /// The same for the program.
    ProgramLine(usize),
    /// Something else, such as that the program isn't a proof, or not of these
    /// claims.
    Other(String),
}

/// A layer that is proved right.
pub struct Certified {
    runner: Runner,
    layer: Layer,
}

impl Certified {
    pub closed spec fn ok(self) -> bool {
        self.runner.ok() && is_right(self.runner.functions(), self.layer)
    }

    pub closed spec fn functions(self) -> Functions {
        self.runner.functions()
    }

    pub closed spec fn layer(self) -> Layer {
        self.layer
    }

    /// Checks two programs that prove a layer right. The first is about its printer
    /// and parser, and starts with `some`, the definitions of those. The other one
    /// starts with all of the layer's definitions, which start with the same.
    pub fn new(
        layer: Layer, some: Vec<Command>, all: Vec<Command>,
        about_text: Vec<Command>, about_meaning: Vec<Command>,
    ) -> (r: Result<Certified>)
        ensures r matches Ok(c) ==> c.ok() && c.layer() == layer
            && c.functions() == functions_of(proof::program(all@)),
    {
        let ghost (fewer, fs) = (functions_of(proof::program(some@)), functions_of(proof::program(all@)));
        let n = layer;
        has_answers(some.as_slice(), &all)?;
        has_helpers(all.as_slice(), n)?;
        let runner = Runner::new(all.as_slice())?;

        let parsed = |x: u32| -> (t: Term)
            ensures proof::term(t) == one(n.parse, language::Term::Var(x)) { of(n.parse, var(x)) };
        let text = || -> (t: Term)
            ensures proof::term(t) == one(n.print, v0()) { of(n.print, var(0)) };
        let mut claims = some;
        claim(&mut claims, of(n.parse, text()),
            call_of(n.and, of(n.nul_free, text()), bit_then(true, var(0))));
        claim(&mut claims, call_of(n.and, parsed(0), of(n.print, of(n.tail, parsed(0)))),
            call_of(n.and, parsed(0), var(0)));
        claim(&mut claims,
            call_of(n.and, parsed(0),
                call_of(n.and, parsed(1), of(n.parse, call_of(n.append, var(0), var(1))))),
            call_of(n.and, parsed(0),
                call_of(n.and, parsed(1), call_of(n.append, parsed(0), of(n.tail, parsed(1))))));
        check_claims(claims.as_slice(), about_text)?;
        proof {
            let p = proof::program(claims@);
            still_true(p, fs, complete(n));
            still_true(p, fs, sound(n));
            still_true(p, fs, parse_joining(n));
        }

        let mut claims = all;
        claim(&mut claims,
            call_of(n.and, of(n.nul_free, text()), of(n.print, of(n.meaning, var(0)))),
            call_of(n.and, of(n.nul_free, text()), of(n.filter, text())));
        claim(&mut claims,
            call_of(n.and, of(n.nul_free, text()),
                of(n.nul_free, of(n.print, of(n.meaning, var(0))))),
            of(n.nul_free, text()));
        claim(&mut claims,
            call_of(n.and, parsed(0),
                of(n.meaning, call_of(n.append, of(n.tail, parsed(0)), var(1)))),
            call_of(n.and, parsed(0),
                call_of(n.append, of(n.meaning, of(n.tail, parsed(0))), of(n.meaning, var(1)))));
        check_claims(claims.as_slice(), about_meaning)?;
        proof {
            let p = proof::program(claims@);
            assert(states(p, rule(n).0, rule(n).1));
            assert(states(p, stays_clean(n).0, stays_clean(n).1));
            assert(states(p, meaning_joining(n).0, meaning_joining(n).1));
        }
        Ok(Certified { runner, layer })
    }

    /// Checks that a program proves what a source claims, and gives the claims.
    ///
    /// If this accepts it, the claims are the ones that a person sees in the source,
    /// and each of them is true of the functions that they define.
    pub fn verify(&mut self, source: &[u8], program: Vec<Command>)
        -> (r: std::result::Result<Vec<Command>, Wrong>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).functions() == old(self).functions(),
            final(self).layer() == old(self).layer(),
            r matches Ok(claims) ==> verified(old(self).functions(), old(self).layer(),
                source@, proof::program(claims@))
                && proves(proof::program(program@), proof::program(claims@)),
    {
        let n = self.layer;
        let ghost fs = self.runner.functions();
        let claims = read_source(&mut self.runner, n.parse, Some(n.meaning), source)?;
        proof {
            it_joins(fs, n);
            let (text, asked) = (bits_in(source@), proof::program(claims@));
            assert(says(fs, n.parse, n.meaning, source@, asked));
            let read = choose|p: Program| #[trigger] parses(fs, n.parse, text, p)
                && means(fs, n.meaning, p, asked);
            parsed_is_text(fs, n, text, read);
            meaning_is_filter(fs, n, text, read, asked);
            shows_only_these(fs, n, text, asked);
        }
        match check_claims(claims.as_slice(), program) {
            Ok(()) => Ok(claims),
            Err(why) => Err(Wrong::Other(why)),
        }
    }

    /// The same for the bytes of two files: a source, and a program in the binary
    /// format.
    pub fn verify_bytes(&mut self, source: &[u8], program: &[u8])
        -> (r: std::result::Result<Vec<Command>, Wrong>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).functions() == old(self).functions(),
            final(self).layer() == old(self).layer(),
            r matches Ok(claims) ==> verified(old(self).functions(), old(self).layer(),
                source@, proof::program(claims@))
                && exists|p: Program| language::holds(program@, #[trigger] encode(p))
                    && proves(p, proof::program(claims@)),
    {
        match decode_bytes(program) {
            Ok(program) => self.verify(source, program),
            Err(why) => Err(Wrong::Other(why)),
        }
    }

    /// The same for two texts: a source, and a program written in this layer.
    pub fn verify_text(&mut self, source: &[u8], program: &[u8])
        -> (r: std::result::Result<Vec<Command>, VerifyError>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).functions() == old(self).functions(),
            final(self).layer() == old(self).layer(),
            r matches Ok(claims) ==> verified(old(self).functions(), old(self).layer(),
                source@, proof::program(claims@))
                && exists|p: Program|
                    #[trigger] is_text_of(old(self).functions(), old(self).layer(), bits_in(program@), p)
                    && proves(p, proof::program(claims@)),
    {
        let n = self.layer;
        let ghost fs = self.runner.functions();
        let commands = match read_source(&mut self.runner, n.parse, None, program) {
            Ok(commands) => commands,
            Err(Wrong::Line(i)) => return Err(VerifyError::ProgramLine(i)),
            Err(Wrong::Other(why)) => return Err(VerifyError::Other(why)),
        };
        proof {
            it_joins(fs, n);
            parsed_is_text(fs, n, bits_in(program@), proof::program(commands@));
        }
        match self.verify(source, commands) {
            Ok(claims) => Ok(claims),
            Err(Wrong::Line(i)) => Err(VerifyError::SourceLine(i)),
            Err(Wrong::Other(why)) => Err(VerifyError::Other(why)),
        }
    }
}

/// What it means that the claims of a source are verified.
pub open spec fn verified(fs: Functions, layer: Layer, source: Seq<u8>, claims: Program) -> bool {
    &&& shows(fs, layer, bits_in(source), claims)
    &&& only_these(fs, layer, bits_in(source), claims)
    &&& all_true(claims)
    // They are well-formed: their functions are well defined, and each only calls
    // functions defined before it.
    &&& soundness::valid_functions(functions_of(claims))
    &&& crate::claims::only_claims(claims) && crate::claims::understood(claims)
}

/// Whether a program has the text that a person sees as the claims of a source
/// exactly if it's these claims. So whatever program a person takes that text for,
/// it's the one that was verified.
pub open spec fn only_these(fs: Functions, layer: Layer, source: Bits, claims: Program) -> bool {
    forall|other: Program| #[trigger] call(fs, layer.print as nat, encode(other), seq![])
        == call(fs, layer.filter as nat, source, seq![]) <==> other == claims
}

/// What it means that a program proves some claims.
pub open spec fn proves(program: Program, claims: Program) -> bool {
    answers(program, claims) && follows_rules(program)
}

/// What some claims state is still true with more functions.
proof fn still_true(claims: Program, more: Functions, sides: (language::Term, language::Term))
    requires
        all_true(claims), crate::claims::understood(claims), states(claims, sides.0, sides.1),
        crate::unfolding::has_more(more, functions_of(claims)),
    ensures holds(more, sides),
{
    let fs = functions_of(claims);
    crate::claims::only_calls_what_is_defined(claims);
    let rest = more.skip(fs.len() as int);
    assert(more =~= fs + rest) by {
        assert forall|n: int| 0 <= n < fs.len() implies fs[n] == more[n] by {
            assert(more.take(fs.len() as int)[n] == more[n]);
        }
    }
    soundness::true_with_more(fs, rest, sides.0, sides.1);
}

} // verus!
