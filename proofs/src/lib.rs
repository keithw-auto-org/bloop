//! Proofs in Bloop, made with the tactics in `bloop_prove`. Each module
//! generates a proof as a program for the checker, and can check that a
//! program proves what it should.

pub mod text;
pub mod meaning;
mod inverse;
mod strings;

use bloop::{ProvedLayer, Command, Layer, Result};
use bloop_ascii::functions as f;

/// Canonical ASCII, as a layer that is proved right. This makes both proofs, which
/// takes most of the time. `proved_ascii_by` takes them from elsewhere.
pub fn proved_ascii() -> Result<ProvedLayer> {
    proved_ascii_by(text::prove(), meaning::prove())
}

/// The same, with proofs that were made before. It doesn't matter where they are
/// from, since this checks them.
pub fn proved_ascii_by(text: Vec<Command>, meaning: Vec<Command>) -> Result<ProvedLayer> {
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
    ProvedLayer::new(layer, bloop_ascii::parser_definitions(), definitions, text, meaning)
}
