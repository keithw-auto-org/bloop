//! A checker for Bloop, a quantifier-free equational logic of finite bitstrings.
//!
//! Checking mirrors the design doc: decode the binary format (`decode`), then
//! validate and check each command in order (`check`), normalizing terms
//! with `eval`. The checker's terms are hash-consed, in a `store`. `encode`
//! is the inverse of `decode`.

#![forbid(unsafe_code)]

#[cfg(verus_only)]
mod agreement;
mod check;
mod claims;
mod decode;
mod encode;
mod eval;
pub mod grammar;
mod hash;
mod layer;
mod leap;
#[cfg(verus_only)]
mod proof;
mod runner;
mod store;
mod table;
mod term;
#[cfg(verus_only)]
mod unfolding;
mod uses;
mod words;

#[cfg(test)]
mod tests;

pub use check::{Checker, Work, check_bits, check_bytes, check_commands};
pub use claims::{check_claims, check_claims_in};
pub use decode::{Packed, decode, decode_bytes, is_program, split_first, unpad};
pub use encode::{encode, pack};
pub use grammar::{AND, SAME, WELL_FORMED, definitions};
pub use layer::{Layer, ProvedLayer, Wrong, read_text};
pub use runner::Runner;
pub use term::{Atom, Head, Step, Tail, Term};

#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

// What Verus needs for the proofs in `proof`, by the names that they use.
#[cfg(verus_only)]
#[path = "../../spec/language.rs"]
mod language;
#[cfg(verus_only)]
#[path = "../../spec/rules.rs"]
mod rules;
#[cfg(verus_only)]
#[path = "../../spec/soundness.rs"]
mod soundness;
#[cfg(verus_only)]
#[path = "../../spec/unambiguous.rs"]
mod unambiguous;

pub type Result<T> = std::result::Result<T, String>;

verus! {

/// Which case of a definition a function equation states.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    E,
    Zero,
    One,
}

/// A named equation: `fN@e`, `fN@0`, `fN@1`, or the theorem `tN`.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Eqn {
    Fn(u32, Case),
    Thm(u32),
}

/// What a command takes where it expects a fact: a named equation, or a term `t`, meaning `t = t`.
#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fact {
    Eqn(Eqn),
    Term(Term),
}

#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// `define base step0 step1`
    Define([Term; 3]),
    /// `rewrite fact PATH EQN?`, where no equation means normalize. The path
    /// has at least one letter.
    Rewrite(Fact, Vec<Step>, Option<Eqn>),
    /// `induct fN P T fact-e fact-0 fact-1`
    /// P must be independent of v0. Unless P is v1, recursive calls
    /// must pass v1 unchanged.
    Induct(u32, Term, Term, [Fact; 3]),
    /// `qed EQN lhs rhs`
    Qed(Eqn, Term, Term),
}

} // verus!


impl Command {
    /// Whether this command makes a theorem.
    fn makes_theorem(&self) -> bool {
        matches!(self, Command::Rewrite(..) | Command::Induct(..))
    }

    /// The theorems this command cites.
    fn theorems(&self) -> impl Iterator<Item = u32> {
        let (facts, eqn): (&[Fact], _) = match self {
            Command::Define(_) => (&[], None),
            Command::Rewrite(fact, _, eqn) => (std::slice::from_ref(fact), *eqn),
            Command::Induct(_, _, _, facts) => (facts, None),
            Command::Qed(eqn, ..) => (&[], Some(*eqn)),
        };
        let in_facts = facts.iter().filter_map(|fact| match fact {
            Fact::Eqn(eqn) => Some(*eqn),
            Fact::Term(_) => None,
        });
        let theorem = |eqn| match eqn {
            Eqn::Thm(n) => Some(n),
            Eqn::Fn(..) => None,
        };
        in_facts.chain(eqn).filter_map(theorem)
    }
}
