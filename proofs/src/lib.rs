//! Proofs in Bloop, made with the tactics in `bloop_prove`. Each module
//! generates a proof as a program for the checker, and can check that a
//! certificate proves what it should.

pub mod canonical;
pub mod meaning;
mod inverse;
mod strings;

use bloop::{Certified, Layer, Result};
use bloop_ascii::functions as f;

/// Canonical ASCII, as a layer that is proved right. This makes both proofs, and
/// checks them.
pub fn certified_ascii() -> Result<Certified> {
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
    let some = bloop_ascii::parser_definitions();
    Certified::new(layer, some, definitions, canonical::prove(), meaning::prove())
}
