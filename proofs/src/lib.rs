//! Proofs in Bloop, made with the tactics in `bloop_prove`. Each module
//! generates a proof as a program for the checker, and can check that a
//! certificate proves what it should.

pub mod canonical;
pub mod meaning;
mod inverse;
mod strings;

use bloop::{Certified, Command, Layer, Result};
use bloop_ascii::functions as f;

/// Canonical ASCII, as a layer that is proved right. This makes both proofs, which
/// takes most of the time. `certified_ascii_by` takes them from elsewhere.
pub fn certified_ascii() -> Result<Certified> {
    certified_ascii_by(canonical::prove(), meaning::prove())
}

/// The same, with proofs that were made before. It doesn't matter where they are
/// from, since this checks them.
pub fn certified_ascii_by(canonical: Vec<Command>, meaning: Vec<Command>) -> Result<Certified> {
    let (definitions, filter) = meaning::definitions();
    let layer = Layer {
        tail: f::TAIL,
        append: f::APPEND,
        and: f::AND,
        nul_free: f::NUL_FREE,
        print: f::PRINT,
        parse: f::PARSE,
        meaning: f::MEANING,
        filter,
    };
    Certified::new(layer, bloop_ascii::parser_definitions(), definitions, canonical, meaning)
}
