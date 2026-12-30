//! Running functions written in Bloop.

use crate::check::{Checker, Work};
use crate::claims::has_answers;
use crate::decode::{error, is_program};
use crate::grammar::{self, SAME, WELL_FORMED};
use crate::{Command, Result, Tail, Term};
#[cfg(verus_only)]
use crate::{
    agreement::{on_bloop, same_is, they_agree},
    check::runs_further,
    claims::functions_in_two,
    grammar::bloop_functions,
    language::{self, Bits, Functions, call, functions_of, value},
    proof::{self, with_bits},
    rules::{self, State},
    soundness,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// Some definitions, whose functions are run by having a checker normalize calls of them.
///
/// ```
/// let mut runner = bloop::Runner::new(&bloop::definitions()).unwrap();
/// assert_eq!(runner.call(bloop::SAME, vec![true]).unwrap(), [true]);
/// ```
///
/// Nobody else can say that some definitions are Bloop's own. Only Verus would notice if
/// they weren't, and then this would give wrong answers:
///
/// ```compile_fail,E0624
/// let mut runner = bloop::Runner::with(&bloop::definitions(), true).unwrap();
/// ```
pub struct Runner {
    checker: Checker,
    /// Whether they start with Bloop's own functions. What some of those compute is proved
    /// in `agreement.rs`, so that can be done without running them.
    on_bloop: bool,
}

impl Runner {
    /// The functions that this can run.
    pub closed spec fn functions(self) -> Functions {
        self.checker.state().functions
    }

    pub closed spec fn ok(self) -> bool {
        self.checker.ok() && (self.on_bloop ==> on_bloop(self.checker.state().functions))
    }

    pub fn new(definitions: &[Command]) -> (r: Result<Runner>)
        ensures r matches Ok(runner) ==> runner.ok()
            && runner.functions() == functions_of(proof::program(definitions@)),
    {
        Runner::with(definitions, starts_with_bloop(definitions))
    }

    /// The same for a layer, whose definitions have to start with Bloop's own.
    pub(crate) fn for_layer(definitions: &[Command]) -> (r: Result<Runner>)
        ensures r matches Ok(runner) ==> runner.ok()
            && runner.functions() == functions_of(proof::program(definitions@))
            && on_bloop(runner.functions()),
    {
        if !starts_with_bloop(definitions) {
            return Err(error("the layer doesn't start with the definitions of the one below"));
        }
        Runner::with(definitions, true)
    }

    /// The same, if it's known whether the definitions start with Bloop's own. Only Verus
    /// makes sure that this is right, so it's not for others to use.
    fn with(definitions: &[Command], known: bool) -> (r: Result<Runner>)
        requires known ==> on_bloop(functions_of(proof::program(definitions@))),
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
        Ok(Runner { checker, on_bloop: known })
    }

    /// Whether the functions start with Bloop's own.
    pub fn is_on_bloop(&self) -> (yes: bool)
        requires self.ok(),
        ensures yes ==> on_bloop(self.functions()),
    {
        self.on_bloop
    }

    /// The value of `f x e`.
    pub fn call(&mut self, f: u32, x: Vec<bool>) -> (r: Result<Vec<bool>>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).functions() == old(self).functions(),
            r matches Ok(v) ==> v@ == call(old(self).functions(), f as nat, x@, seq![]),
    {
        let ghost (fs, bits) = (self.functions(), x@);
        if self.on_bloop && f == SAME {
            proof { same_is(fs, bits); }
            return Ok(x);
        }
        if self.on_bloop && f == WELL_FORMED {
            proof { they_agree(fs, bits); }
            let mut answer = Vec::new();
            if is_program(x.as_slice()) {
                answer.push(true);
                proof { assert(answer@ =~= seq![true]); }
            } else {
                proof { assert(answer@ =~= seq![]); }
            }
            return Ok(answer);
        }
        let a = Term { bits: x, tail: Tail::E };
        let b = Term { bits: Vec::new(), tail: Tail::E };
        let t = Term { bits: Vec::new(), tail: Tail::Call(f, Box::new(a), Box::new(b)) };
        let mut v = self.checker.normalize_owned(t)?;
        let literal = match v.tail { Tail::E => true, _ => false };
        if !literal {
            return Err(error("a call without variables gives a literal"));
        }
        proof {
            let vars: language::Values = |n: u32| seq![];
            self.checker.has_valid_functions();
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
        Ok(bits)
    }
}

/// Whether some definitions start with Bloop's own.
fn starts_with_bloop(definitions: &[Command]) -> (yes: bool)
    ensures yes ==> on_bloop(functions_of(proof::program(definitions@))),
{
    // Only the first ones matter for that.
    let bloops = grammar::definitions();
    let most = if definitions.len() < bloops.len() { definitions.len() } else { bloops.len() };
    let (first, _rest) = definitions.split_at(most);
    let yes = has_answers(bloops.as_slice(), first).is_ok();
    proof {
        let all = proof::program(definitions@);
        let (some, others) = (proof::program(first@), proof::program(_rest@));
        assert(all =~= some + others);
        functions_in_two(some, others);
        if yes {
            let (fs, bloop) = (functions_of(all), bloop_functions());
            assert(functions_of(some).take(bloop.len() as int) == bloop);
            assert(fs.take(bloop.len() as int) =~= bloop);
        }
    }
    yes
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

} // verus!

impl Runner {
    /// What this has done so far.
    pub fn work(&self) -> Work {
        self.checker.work()
    }
}
