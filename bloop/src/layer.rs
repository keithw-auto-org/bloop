//! Running functions written in Bloop, and what a layer made of them says.
//!
//! A layer has a function that parses its source, and one that says what a
//! program in it claims. This applies them to a source, and checks that another
//! program proves the claims.

use crate::check::Checker;
use crate::claims::check_claims;
use crate::decode::{bits_of, decode, error};
use crate::{Command, Result, Tail, Term};
#[cfg(verus_only)]
use crate::{
    check::runs_further,
    language::{self, Bits, Functions, Program, all_true, bits_in, call, encode, functions_of, value},
    proof::{self, with_bits},
    rules::{self, State},
    soundness,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// How many steps running a function may take: for each bit of its input, and
/// besides. To parse canonical ASCII takes up to about 80 for each bit, however
/// long the line is, and about 20,000 for a short one. Nothing takes more.
const STEPS_PER_BIT: usize = 200;
const STEPS_TO_START: usize = 100_000;

/// Some definitions, whose functions are run by having a checker normalize
/// calls of them.
pub struct Runner(Checker);

impl Runner {
    /// The functions that this can run.
    pub closed spec fn functions(self) -> Functions {
        self.0.state().functions
    }

    pub closed spec fn ok(self) -> bool {
        self.0.ok()
    }

    pub fn new(definitions: &[Command]) -> (r: Result<Runner>)
        ensures r matches Ok(runner) ==> runner.ok()
            && runner.functions() == functions_of(proof::program(definitions@)),
    {
        let mut checker = Checker::new();
        let ghost (start, all) = (checker.state(), proof::program(definitions@));
        let count = definitions.len();
        let mut i = 0;
        proof { assert(all.take(0) =~= seq![]); }
        while i < count
            invariant
                i <= count, count == definitions@.len(), all == proof::program(definitions@),
                checker.ok(), start == (State { functions: seq![], theorems: seq![] }),
                rules::runs(start, all.take(i as int), checker.state()),
            decreases count - i,
        {
            let ghost before = checker.state();
            checker.run(&definitions[i])?;
            proof {
                runs_further(start, all.take(i as int), before, all[i as int], checker.state());
                assert(all.take(i as int).push(all[i as int]) =~= all.take(i + 1));
            }
            i += 1;
        }
        proof {
            assert(all.take(i as int) =~= all);
            soundness::all_is_true(all, checker.state());
        }
        Ok(Runner(checker))
    }

    /// The value of `f x e`, or `None` if it takes far more steps than reading x
    /// should. Without that, a parser could spend all time and memory on a number
    /// with thousands of digits, only to reject it.
    ///
    /// This limit is a rule of thumb for functions like those of canonical ASCII,
    /// and not a bound on memory: one step can copy a long string, so a function
    /// made for it can still give an enormous value in few steps.
    pub fn call(&mut self, f: u32, x: Vec<bool>) -> (r: Result<Option<Vec<bool>>>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).functions() == old(self).functions(),
            r matches Ok(Some(v)) ==> v@ == call(old(self).functions(), f as nat, x@, seq![]),
    {
        let ghost (fs, bits) = (self.functions(), x@);
        let limit = x.len().saturating_mul(STEPS_PER_BIT).saturating_add(STEPS_TO_START);
        let a = Term { bits: x, tail: Tail::E };
        let b = Term { bits: Vec::new(), tail: Tail::E };
        let t = Term { bits: Vec::new(), tail: Tail::Call(f, Box::new(a), Box::new(b)) };
        let mut v = match self.0.normalize(&t, Some(limit))? {
            Some(v) => v,
            None => return Ok(None),
        };
        let literal = match v.tail { Tail::E => true, _ => false };
        if !literal {
            return Err(error("a call without variables gives a literal"));
        }
        proof {
            let vars: language::Values = |n: u32| seq![];
            self.0.has_valid_functions();
            let (s, u) = (proof::term(t), proof::term(v));
            let n = choose|n: nat| rules::unfolds_in(fs, s, u, n);
            soundness::unfolds_value(fs, s, u, n, vars);
            value_after_bits(fs, v.bits@, language::Term::E, vars);
            value_after_bits(fs, bits, language::Term::E, vars);
            assert(proof::term(a) == with_bits(bits, language::Term::E));
            assert(proof::term(b) == language::Term::E);
            assert(s == language::Term::Call(f, Box::new(proof::term(a)), Box::new(proof::term(b))));
            assert(bits + seq![] =~= bits);
            assert(v.bits@ + seq![] =~= v.bits@);
        }
        let mut bits: Vec<bool> = Vec::new();
        std::mem::swap(&mut bits, &mut v.bits);
        Ok(Some(bits))
    }
}

proof fn value_after_bits(fs: Functions, bits: Bits, t: language::Term, vars: language::Values)
    ensures value(fs, with_bits(bits, t), vars) == bits + value(fs, t, vars),
    decreases bits.len(),
{
    if bits.len() == 0 {
        assert(bits + value(fs, t, vars) =~= value(fs, t, vars));
    } else {
        value_after_bits(fs, bits.drop_first(), t, vars);
        assert(value(fs, with_bits(bits, t), vars) =~= bits + value(fs, t, vars));
    }
}

/// Whether a function `parse` reads this source as a program: it gives a 1, and
/// then the program's bits.
pub open spec fn parses(fs: Functions, parse: u32, source: Bits, program: Program) -> bool {
    call(fs, parse as nat, source, seq![]) == seq![true] + encode(program)
}

/// Whether a function `meaning` says that a program claims this.
pub open spec fn means(fs: Functions, meaning: u32, program: Program, claims: Program) -> bool {
    call(fs, meaning as nat, encode(program), seq![]) == encode(claims)
}

/// If two sources are parsed, then both together are, as both programs.
pub open spec fn parses_in_parts(fs: Functions, parse: u32, a: Bits, b: Bits, p: Bits, q: Bits) -> bool {
    let of = |source: Bits| call(fs, parse as nat, source, seq![]);
    of(a) == seq![true] + p && of(b) == seq![true] + q ==> of(a + b) == seq![true] + p + q
}

/// If a source is parsed as p, then what p and q claim together is what p does,
/// and then what q does.
pub open spec fn means_in_parts(
    fs: Functions, parse: u32, meaning: u32, a: Bits, p: Bits, q: Bits,
) -> bool {
    let of = |program: Bits| call(fs, meaning as nat, program, seq![]);
    call(fs, parse as nat, a, seq![]) == seq![true] + p ==> of(p + q) == of(p) + of(q)
}

/// Whether a source can be parsed a part at a time. For canonical ASCII, this is
/// a statement that a certificate of the `proofs` crate proves in Bloop:
/// `parse_joining_statement`.
pub open spec fn parse_joins(fs: Functions, parse: u32) -> bool {
    forall|a: Bits, b: Bits, p: Bits, q: Bits| #[trigger] parses_in_parts(fs, parse, a, b, p, q)
}

/// Whether what a source claims can be found a part at a time too. That is
/// `source_joining_statement`.
pub open spec fn joins(fs: Functions, parse: u32, meaning: u32) -> bool {
    &&& parse_joins(fs, parse)
    &&& forall|a: Bits, p: Bits, q: Bits| #[trigger] means_in_parts(fs, parse, meaning, a, p, q)
}

/// Whether some claims are what a source says: what `meaning` gives for the
/// program that `parse` gives for it.
pub open spec fn says(fs: Functions, parse: u32, meaning: u32, source: Seq<u8>, claims: Program) -> bool {
    exists|program: Program| #[trigger] parses(fs, parse, bits_in(source), program)
        && means(fs, meaning, program, claims)
}

/// One more line can be parsed after those before it.
proof fn one_more_parsed(
    fs: Functions, parse: u32, before: Bits, p: Program, line: Bits, q: Program,
)
    requires
        parse_joins(fs, parse), parses(fs, parse, before, p),
        call(fs, parse as nat, line, seq![]) == seq![true] + encode(q),
    ensures parses(fs, parse, before + line, p + q),
{
    assert(parses_in_parts(fs, parse, before, line, encode(p), encode(q)));
    proof::encode_in_two(p, q);
    assert(seq![true] + encode(p) + encode(q) =~= seq![true] + encode(p + q));
}

/// One more line can be added to those before it.
proof fn one_more_line(
    fs: Functions, parse: u32, meaning: u32,
    before: Bits, p: Program, c: Program, line: Bits, q: Program, d: Program,
)
    requires
        joins(fs, parse, meaning),
        parses(fs, parse, before, p), means(fs, meaning, p, c),
        call(fs, parse as nat, line, seq![]) == seq![true] + encode(q),
        call(fs, meaning as nat, encode(q), seq![]) == encode(d),
    ensures parses(fs, parse, before + line, p + q), means(fs, meaning, p + q, c + d),
{
    assert(parses_in_parts(fs, parse, before, line, encode(p), encode(q)));
    assert(means_in_parts(fs, parse, meaning, before, encode(p), encode(q)));
    proof::encode_in_two(p, q);
    proof::encode_in_two(c, d);
    assert(seq![true] + encode(p) + encode(q) =~= seq![true] + encode(p + q));
}

/// What went wrong with a source.
#[derive(Debug)]
#[verifier::external_derive]
pub enum Wrong {
    /// The parser doesn't accept this line. The first is 0.
    Line(usize),
    /// Reading this line takes too many steps. That is most likely because it's
    /// malformed, but it isn't certain to be.
    Limit(usize),
    Other(String),
}

/// The program that a source stands for, and what it claims. This goes a line at
/// a time, since working out all of it at once takes memory for every bit.
pub fn read_source(runner: &mut Runner, parse: u32, meaning: Option<u32>, source: &[u8])
    -> (r: std::result::Result<Vec<Command>, Wrong>)
    requires old(runner).ok(),
    ensures
        final(runner).ok(), final(runner).functions() == old(runner).functions(),
        r matches Ok(read) ==> match meaning {
            Some(meaning) => joins(old(runner).functions(), parse, meaning)
                ==> says(old(runner).functions(), parse, meaning, source@, proof::program(read@)),
            None => parse_joins(old(runner).functions(), parse)
                ==> parses(old(runner).functions(), parse, bits_in(source@), proof::program(read@)),
        },
{
    // These are only used by way of the facts about them.
    hide(joins);
    hide(parse_joins);
    hide(parses);
    hide(means);
    hide(encode);
    hide(bits_in);
    let ghost fs = runner.functions();
    let ghost mut program: Program = seq![];
    let mut read: Vec<Command> = Vec::new();
    let (mut start, mut line) = (0, 0usize);
    let count = source.len();
    // Without any lines, there is nothing.
    match empty_source(runner, parse, meaning) {
        Ok(()) => {}
        Err(why) => return Err(Wrong::Other(why)),
    }
    proof {
        reveal(bits_in);
        assert(bits_in(source@.take(0)) =~= seq![]);
        assert(proof::program(read@) =~= seq![]);
    }
    while start < count
        invariant
            start <= count, count == source@.len(), line <= start,
            runner.ok(), runner.functions() == fs, fs == old(runner).functions(),
            match meaning {
                Some(meaning) => joins(fs, parse, meaning)
                    ==> parses(fs, parse, bits_in(source@.take(start as int)), program)
                        && means(fs, meaning, program, proof::program(read@)),
                None => program == proof::program(read@)
                    && (parse_joins(fs, parse)
                        ==> parses(fs, parse, bits_in(source@.take(start as int)), program)),
            },
        decreases count - start,
    {
        // The line, with its line feed.
        let mut end = start;
        while end < count && source[end] != 10
            invariant start <= end <= count, count == source@.len(),
            decreases count - end,
        {
            end += 1;
        }
        if end < count {
            end += 1;
        }
        let bits = bits_of(source, start, end);
        let parsed = match runner.call(parse, bits) {
            Ok(Some(parsed)) => parsed,
            Ok(None) => return Err(Wrong::Limit(line)),
            Err(why) => return Err(Wrong::Other(why)),
        };
        // The parser gives a 1 and then the program, or nothing.
        if parsed.len() == 0 || !parsed[0] {
            return Err(Wrong::Line(line));
        }
        let own = parsed.as_slice().split_at(1).1;
        let commands = match decode(own) {
            Ok(commands) => commands,
            Err(why) => return Err(Wrong::Other(why)),
        };
        let ghost here = proof::program(commands@);
        proof { assert(parsed@ =~= seq![true] + own@); }
        let mut new = commands;
        if let Some(meaning) = meaning {
            let claimed = match runner.call(meaning, to_vec(own)) {
                Ok(Some(claimed)) => claimed,
                Ok(None) => return Err(Wrong::Limit(line)),
                Err(why) => return Err(Wrong::Other(why)),
            };
            new = match decode(claimed.as_slice()) {
                Ok(new) => new,
                Err(why) => return Err(Wrong::Other(why)),
            };
        }
        let ghost was = proof::program(read@);
        let ghost added = proof::program(new@);
        proof {
            let (a, b) = (source@.take(start as int), source@.subrange(start as int, end as int));
            assert(source@.take(end as int) =~= a + b);
            proof::bits_in_two(a, b);
        }
        append(&mut read, new);
        proof {
            assert(proof::program(read@) =~= was + added);
            if meaning is None && parse_joins(fs, parse) {
                let (a, b) = (source@.take(start as int), source@.subrange(start as int, end as int));
                one_more_parsed(fs, parse, bits_in(a), program, bits_in(b), here);
            }
            if let Some(meaning) = meaning {
                if joins(fs, parse, meaning) {
                    let (a, b) = (source@.take(start as int), source@.subrange(start as int, end as int));
                    one_more_line(fs, parse, meaning, bits_in(a), program, was, bits_in(b), here, added);
                }
            }
            program = program + here;
        }
        start = end;
        line += 1;
    }
    proof { assert(source@.take(start as int) =~= source@); }
    Ok(read)
}

/// Makes sure that an empty source is an empty program, which claims nothing.
fn empty_source(runner: &mut Runner, parse: u32, meaning: Option<u32>) -> (r: Result<()>)
    requires old(runner).ok(),
    ensures
        final(runner).ok(), final(runner).functions() == old(runner).functions(),
        r is Ok ==> {
            let fs = old(runner).functions();
            &&& parses(fs, parse, seq![], seq![])
            &&& meaning matches Some(meaning) ==> means(fs, meaning, seq![], seq![])
        },
{
    let parsed = runner.call(parse, Vec::new())?.unwrap_or(Vec::new());
    if parsed.len() != 1 || !parsed[0] {
        return Err(error("an empty source isn't an empty program"));
    }
    proof {
        assert(parsed@ =~= seq![true] + encode(seq![]));
        assert(Seq::<bool>::empty() =~= seq![]);
    }
    if let Some(meaning) = meaning {
        let claimed = match runner.call(meaning, Vec::new())? {
            Some(claimed) => claimed,
            None => return Err(error("it takes too long to see what nothing means")),
        };
        if claimed.len() != 0 {
            return Err(error("an empty program claims something"));
        }
        proof { assert(claimed@ =~= encode(seq![])); }
    }
    Ok(())
}

/// Checks that a program proves what a source says, in the layer that these
/// definitions make with their functions `parse` and `meaning`. Gives the claims.
///
/// If this accepts it, then every claim is true. And if parsing a source and
/// finding what it claims can be done a line at a time, as `joins` says, then the
/// claims are what the whole source says.
pub fn verify_source(
    definitions: &[Command], parse: u32, meaning: u32, source: &[u8], program: Vec<Command>,
) -> (r: std::result::Result<Vec<Command>, Wrong>)
    ensures r matches Ok(claims) ==> {
        let fs = functions_of(proof::program(definitions@));
        &&& all_true(proof::program(claims@))
        &&& joins(fs, parse, meaning)
            ==> says(fs, parse, meaning, source@, proof::program(claims@))
    },
{
    // These are only passed on.
    hide(joins);
    hide(says);
    hide(all_true);
    hide(functions_of);
    let mut runner = match Runner::new(definitions) {
        Ok(runner) => runner,
        Err(why) => return Err(Wrong::Other(why)),
    };
    let claims = read_source(&mut runner, parse, Some(meaning), source)?;
    match check_claims(claims.as_slice(), program) {
        Ok(()) => Ok(claims),
        Err(why) => Err(Wrong::Other(why)),
    }
}

fn append(all: &mut Vec<Command>, more: Vec<Command>)
    ensures final(all)@ == old(all)@ + more@,
{
    let mut more = more;
    all.append(&mut more);
}

fn to_vec(bits: &[bool]) -> (v: Vec<bool>)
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

} // verus!
