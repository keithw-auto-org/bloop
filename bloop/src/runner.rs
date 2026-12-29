//! Running functions written in Bloop.

use crate::check::Checker;
use crate::decode::error;
use crate::{Command, Result, Tail, Term};
#[cfg(verus_only)]
use crate::{
    check::runs_further,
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

    /// How many functions there are.
    pub fn count(&self) -> (count: usize)
        requires self.ok(),
        ensures count == self.functions().len(),
    {
        self.0.count()
    }

    /// The value of `f x e`.
    pub fn call(&mut self, f: u32, x: Vec<bool>) -> (r: Result<Vec<bool>>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).functions() == old(self).functions(),
            r matches Ok(v) ==> v@ == call(old(self).functions(), f as nat, x@, seq![]),
    {
        let ghost (fs, bits) = (self.functions(), x@);
        let a = Term { bits: x, tail: Tail::E };
        let b = Term { bits: Vec::new(), tail: Tail::E };
        let t = Term { bits: Vec::new(), tail: Tail::Call(f, Box::new(a), Box::new(b)) };
        let mut v = self.0.normalize(&t)?;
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
        Ok(bits)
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

} // verus!
