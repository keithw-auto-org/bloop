//! A proof in Bloop that named text is a layer: that its functions satisfy the six equations
//! in `bloop/src/layer.rs`.
//!
//! | Module | What it proves |
//! | --- | --- |
//! | `lowering` | what `lower`, `lift` and `canonicalize` have to do with each other |
//! | `list` | that names are found by their numbers, and numbers by their names |
//! | `structure` | that reading the structure of a program undoes writing it |
//! | `marks` | that names come through in the text that `print` writes |
//! | `parsing` | from those, that parsing undoes printing |
//! | `canonical` | that the canonical version of a program is well-formed |
//!
//! The code here generates the proof, and none of it is trusted.

pub mod canonical;
pub mod list;
pub mod lowering;
pub mod marks;
pub mod parsing;
pub mod structure;

use crate::strings::{Strings, and, yes};
use bloop::{Command, Eqn, Term};
use bloop_named_text::{LAYER, definitions, functions::OR};
use bloop_prove::*;

/// The proof: the definitions of the layer's functions, the proofs of the equations, and a
/// `qed` for each.
pub fn prove() -> Vec<Command> {
    let definitions = definitions();
    let count = definitions.len();
    let mut p = Prover::new(definitions);
    let s = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    let [undone, tokenized] = p.with_local_rules(|p| parsing::equations(p, s));
    let [lowered, lifted, bloop] = p.with_local_rules(|p| lowering::equations(p, s));
    let canonical = p.with_local_rules(|p| canonical::equation(p, s));
    // This one is true of any string, but a layer only needs it for programs.
    let lowered = p.within(&and(&one(LAYER.well_formed, &V0), &HOLE), &lowered);
    for t in [undone, tokenized, lifted, lowered, canonical, bloop] {
        p.qed(&t);
    }
    p.finish(count).program
}

/// What the proof has to say, as a program without a proof.
pub fn claims() -> Vec<Command> {
    let mut claims = definitions();
    let when = |t: Term| and(&one(LAYER.well_formed, &V0), &t);
    let (printed, lowered) = (one(LAYER.print, &V0), one(LAYER.lower, &V0));
    let canonical = one(LAYER.canonicalize, &V0);
    let equations = [
        [one(LAYER.parse, &printed), V0],
        [one(LAYER.tokenize, &printed), printed],
        [canonical.clone(), one(LAYER.lift, &lowered)],
        [one(LAYER.lower, &canonical), lowered.clone()],
        [and(&one(LAYER.well_formed, &canonical), &yes()), yes()],
        [and(&one(bloop::WELL_FORMED, &lowered), &yes()), yes()],
    ];
    claims.extend(equations.map(|[l, r]| Command::Qed(Eqn::Thm(0), when(l), when(r))));
    claims
}
