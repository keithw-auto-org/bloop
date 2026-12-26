//! Proofs in Bloop, made with the tactics in `bloop_prove`. Each module
//! generates a proof as a program for the checker, and can check that a
//! certificate proves what it should.

pub mod canonical;
pub mod meaning;
mod inverse;
mod strings;
