//! A checker for Bloop, a quantifier-free equational logic of finite bitstrings.
//!
//! Checking mirrors the design doc: decode the binary format (`decode`), then
//! validate and check each command in order (`check`). `encode` is the
//! inverse of `decode`.

mod check;
mod decode;
mod encode;
mod term;

#[cfg(test)]
mod tests;

use std::rc::Rc;

pub use check::Checker;
pub use decode::{decode, unpad};
pub use encode::{encode, pack};
pub use term::{Step, Term};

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
    Term(Rc<Term>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// `define base step0 step1`
    Define([Rc<Term>; 3]),
    /// `rewrite fact PATH EQN?`, where no equation means normalize.
    Rewrite(Fact, Vec<Step>, Option<Eqn>),
    /// `induct fN P T fact-e fact-0 fact-1`
    Induct(u32, Rc<Term>, Rc<Term>, [Fact; 3]),
    /// `qed EQN lhs rhs`
    Qed(Eqn, Rc<Term>, Rc<Term>),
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
