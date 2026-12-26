//! A checker for Bloop, a quantifier-free equational logic of finite bitstrings.
//!
//! Checking mirrors the design doc: decode the binary format (`decode`), then
//! validate and check each command in order (`check`), normalizing terms
//! with `eval`. The checker's terms are hash-consed, in a `store`. `encode`
//! is the inverse of `decode`.

mod check;
mod claims;
mod decode;
mod encode;
mod eval;
mod hash;
mod leap;
#[cfg(verus_only)]
mod proof;
mod store;
mod table;
mod term;
#[cfg(verus_only)]
mod unfolding;
mod words;

#[cfg(test)]
mod tests;

pub use check::Checker;
pub use claims::check_claims;
pub use decode::{decode, split_first, unpad};
pub use encode::{encode, pack};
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

/// Checks a program stored in bytes: its bits, then a `1`, then zeros to the byte
/// boundary, with each byte's bits read least significant first.
pub fn check_bytes(bytes: &[u8]) -> Result<()> {
    check_bits(&unpad(bytes)?)
}

/// Checks a program given as its bits.
pub fn check_bits(bits: &[bool]) -> Result<()> {
    check_commands(decode(bits)?)
}

/// Checks an already decoded program. Consume the commands so each can
/// be released as soon as it has been checked.
pub fn check_commands(commands: Vec<Command>) -> Result<()> {
    let last_use = last_uses(&commands);
    let (mut checker, mut made) = (Checker::default(), 0);
    for (i, cmd) in commands.into_iter().enumerate() {
        checker.run(&cmd).map_err(|e| format!("command {i}: {e}"))?;
        // Forget the theorems this command was the last to use, or made for no use.
        let new = cmd.makes_theorem().then_some(made);
        made += u32::from(new.is_some());
        let done = cmd.theorems().chain(new).filter(|&n| last_use[n as usize] == i);
        done.for_each(|n| checker.forget(n));
    }
    Ok(())
}

/// For each theorem a program makes, the last command that cites it, or the
/// command that makes it if none does.
fn last_uses(commands: &[Command]) -> Vec<usize> {
    let mut last = Vec::new();
    for (i, cmd) in commands.iter().enumerate() {
        for n in cmd.theorems() {
            // Citing a theorem that doesn't exist yet is an error, found later.
            if let Some(last) = last.get_mut(n as usize) {
                *last = i;
            }
        }
        if cmd.makes_theorem() {
            last.push(i);
        }
    }
    last
}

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
