//! A checker for Bloop, a quantifier-free equational logic of finite bitstrings.
//!
//! Checking mirrors the design doc: decode the binary format (`decode`), then
//! validate and check each command in order (`check`), normalizing terms
//! with `eval`. The checker's terms are hash-consed, in a `store`. `encode`
//! is the inverse of `decode`.

mod check;
mod decode;
mod encode;
mod eval;
mod hash;
mod store;
mod term;

#[cfg(test)]
mod tests;

pub use check::Checker;
pub use decode::{decode, unpad};
pub use encode::{encode, pack};
pub use term::{Step, Tail, Term};

pub type Result<T> = std::result::Result<T, String>;

/// Which case of a definition a function equation states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    E,
    Zero,
    One,
}

/// A named equation: `fN@e`, `fN@0`, `fN@1`, or the theorem `tN`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Eqn {
    Fn(u32, Case),
    Thm(u32),
}

/// What a command takes where it expects a fact: a named equation, or a term `t`, meaning `t = t`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fact {
    Eqn(Eqn),
    Term(Term),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// `define base step0 step1`
    Define([Term; 3]),
    /// `rewrite fact PATH EQN?`, where no equation means normalize.
    Rewrite(Fact, Vec<Step>, Option<Eqn>),
    /// `induct fN P T fact-e fact-0 fact-1`
    Induct(u32, Term, Term, [Fact; 3]),
    /// `qed EQN lhs rhs`
    Qed(Eqn, Term, Term),
}

/// Checks a program stored in bytes: its bits, then a `1`, then zeros to the byte
/// boundary, with each byte's bits read least significant first.
pub fn check_bytes(bytes: &[u8]) -> Result<()> {
    check_bits(&unpad(bytes)?)
}

/// Checks a program given as its bits.
pub fn check_bits(bits: &[bool]) -> Result<()> {
    let mut checker = Checker::default();
    for (i, cmd) in decode(bits)?.iter().enumerate() {
        checker.run(cmd).map_err(|e| format!("command {i}: {e}"))?;
    }
    Ok(())
}
