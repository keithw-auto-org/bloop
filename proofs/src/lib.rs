//! Proofs in Bloop, made with the tactics in `bloop_prove`: that canonical ASCII is a
//! layer. The module makes the proof as a program for the checker.

pub mod ascii;
mod strings;

use bloop::{Command, ProvedLayer, Result};
use bloop_ascii::{LAYER, definitions};

/// Canonical ASCII, as a layer that is proved right. This makes the proof, which
/// takes most of the time. `proved_ascii_by` takes it from elsewhere.
pub fn proved_ascii() -> Result<ProvedLayer> {
    proved_ascii_by(ascii::prove())
}

/// The same, with a proof that was made before. It doesn't matter where that is from,
/// since this checks it.
pub fn proved_ascii_by(proof: Vec<Command>) -> Result<ProvedLayer> {
    ProvedLayer::new(LAYER, definitions(), proof)
}

/// The same, with the bytes of a file that the proof is in.
pub fn proved_ascii_from(proof: &[u8]) -> Result<ProvedLayer> {
    ProvedLayer::from_bytes(LAYER, definitions(), proof)
}
