//! Proofs in Bloop, made with the tactics in `bloop_prove`: that raw text and named text are
//! layers. Each module makes its proof as a program for the checker.

pub mod named_text;
pub mod raw_text;
mod strings;

use bloop::{Command, ProvedLayer, Result};
use bloop_raw_text::{LAYER, definitions};

/// Raw text, as a layer that is proved right. This makes the proof, which
/// takes most of the time. `proved_raw_text_by` takes it from elsewhere.
pub fn proved_raw_text() -> Result<ProvedLayer> {
    proved_raw_text_by(raw_text::prove())
}

/// The same, with a proof that was made before. It doesn't matter where that is from,
/// since this checks it.
pub fn proved_raw_text_by(proof: Vec<Command>) -> Result<ProvedLayer> {
    ProvedLayer::new(LAYER, definitions(), proof)
}

/// The same, with the bytes of a file that the proof is in.
pub fn proved_raw_text_from(proof: &[u8]) -> Result<ProvedLayer> {
    ProvedLayer::from_bytes(LAYER, definitions(), proof)
}

/// Named text, as a layer that is proved right. This makes the proof, which takes most of the
/// time.
pub fn proved_named_text() -> Result<ProvedLayer> {
    proved_named_text_by(named_text::prove())
}

/// The same, with a proof that was made before. This checks it.
pub fn proved_named_text_by(proof: Vec<Command>) -> Result<ProvedLayer> {
    ProvedLayer::new(bloop_named_text::LAYER, bloop_named_text::definitions(), proof)
}

/// The same, with the bytes of a file that the proof is in.
pub fn proved_named_text_from(proof: &[u8]) -> Result<ProvedLayer> {
    ProvedLayer::from_bytes(bloop_named_text::LAYER, bloop_named_text::definitions(), proof)
}
