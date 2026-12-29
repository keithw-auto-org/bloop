//! What makes a layer: a tiny one that ignores something in both of its steps, and
//! variants that ignore more than they say.

use bloop::{Command, Eqn, Fact, Layer, ProvedLayer, Step, Term, Wrong};
use bloop::{AND, SAME, WELL_FORMED, check_claims, check_commands, encode};
use bloop_prove::*;

/// The functions of a tiny layer. A text has one byte of comment, and then a program.
/// That has one bit that is just for show, like a name, and then a Bloop program. As
/// tokens, and so as what is printed, a comment is blank: all zeros.
struct Tiny {
    definitions: Vec<Command>,
    layer: Layer,
}

/// The layer, where `canonicalize` has these bodies.
fn tiny(canonicalize: [Term; 3]) -> Tiny {
    let mut definitions = bloop::definitions();
    let mut define = |bodies: [Term; 3]| {
        definitions.push(Command::Define(bodies));
        definitions.len() as u32 - 1
    };
    let tail = define([E, V0, V0]);
    // What is left of v0 after 7 bits. So with the one before, this is after a byte.
    let after_byte = (0..7).fold(V0, |t, _| one(tail, &t));
    let blank = |rest: &str, t: &Term| lit(&format!("00000000{rest}"), t);
    let tokenize = define([E, blank("", &after_byte), blank("", &after_byte)]);
    let print = define([blank("", &E), blank("0", &V0), blank("1", &V0)]);
    let without_comment = define([E, after_byte.clone(), after_byte]);
    // It doesn't matter what the answer is, as long as it isn't nothing.
    let answer = |bits| call(AND, &one(WELL_FORMED, &V0), &lit(bits, &E));
    let well_formed = define([E, answer("0"), answer("1101")]);
    let show = define([lit("0", &E), lit("00", &V0), lit("01", &V0)]);
    let canonicalize = define(canonicalize);
    let layer = Layer {
        tokenize,
        print,
        parse: without_comment,
        well_formed,
        lower: tail,
        canonicalize,
        lift: show,
    };
    Tiny { definitions, layer }
}

/// The layer that says what it ignores: that bit becomes a 0.
fn honest() -> Tiny {
    tiny([E, lit("0", &V0), lit("0", &V0)])
}

/// The two sides of an equation that a layer has to satisfy, by its number.
fn equation(tiny: &Tiny, number: usize) -> [Term; 2] {
    let Layer { tokenize, print, parse, well_formed, lower, canonicalize, lift } = tiny.layer;
    let (yes, printed) = (lit("1", &E), one(print, &V0));
    let sides = match number {
        1 => [one(parse, &printed), V0],
        2 => [one(tokenize, &printed), printed],
        3 => [one(canonicalize, &V0), one(lift, &one(lower, &V0))],
        4 => [one(lower, &one(canonicalize, &V0)), one(lower, &V0)],
        5 => [call(AND, &one(well_formed, &one(canonicalize, &V0)), &yes), yes],
        6 => [call(AND, &one(WELL_FORMED, &one(lower, &V0)), &yes), yes],
        _ => panic!("there are six equations"),
    };
    sides.map(|t| call(AND, &one(well_formed, &V0), &t))
}

/// A proof of some of the equations, if they're true.
fn prove_these(tiny: &Tiny, numbers: &[usize]) -> Vec<Command> {
    let count = tiny.definitions.len();
    let mut p = Prover::new(tiny.definitions.clone());
    // What matters of an answer is only whether it's nothing, and it's the same twice.
    for bits in ["0", "1101"] {
        let answer = call(AND, &V0, &lit(bits, &E));
        p.prove_rule(&call(AND, &answer, &V1), &call(AND, &V0, &V1), &[(0, 1)]);
    }
    let twice = call(AND, &V0, &call(AND, &V0, &V1));
    p.prove_rule(&twice, &call(AND, &V0, &V1), &[(0, 1)]);
    for &number in numbers {
        // By cases on the first two bits, which is all that these functions look at.
        let [l, r] = equation(tiny, number);
        let t = p.prove(&l, &r, &[(0, 2)]);
        p.qed(&t);
    }
    p.finish(count).program
}

fn prove(tiny: &Tiny) -> Vec<Command> {
    prove_these(tiny, &[1, 2, 3, 4, 5, 6])
}

/// Makes sure that a program proves these equations about a layer's functions, and not
/// only that it's a proof of something.
fn assert_proves(tiny: &Tiny, equations: Vec<[Term; 2]>, proof: Vec<Command>) {
    let mut claims = tiny.definitions.clone();
    claims.extend(equations.into_iter().map(|[l, r]| Command::Qed(Eqn::Thm(0), l, r)));
    check_claims(&claims, proof).unwrap();
}

/// Makes sure that a layer satisfies every equation but this one, and that this isn't
/// enough. So the equation doesn't follow from the other five.
///
/// That it's false is proved by a program for which its sides are different strings.
fn only_breaks(tiny: &Tiny, number: usize, program: &str, values: [&str; 2]) {
    let others: Vec<usize> = (1..=6).filter(|&n| n != number).collect();
    let proof = prove_these(tiny, &others);
    let equations = others.iter().map(|&n| equation(tiny, n)).collect();
    assert_proves(tiny, equations, proof.clone());
    assert!(ProvedLayer::new(tiny.layer, tiny.definitions.clone(), proof).is_err());

    // To work out both sides for one program takes no more than normalizing them.
    assert_ne!(values[0], values[1]);
    let sides = equation(tiny, number).map(|side| subst(&side, &[(0, lit(program, &E))]));
    let mut proof = tiny.definitions.clone();
    let mut equations = Vec::new();
    for (n, (side, value)) in (0..).zip(sides.into_iter().zip(values)) {
        let value = lit(value, &E);
        proof.push(Command::Rewrite(Fact::Term(side.clone()), vec![Step::B], None));
        proof.push(Command::Qed(Eqn::Thm(n), side.clone(), value.clone()));
        equations.push([side, value]);
    }
    assert_proves(tiny, equations, proof);
}

/// A text with this comment and this bit, for a Bloop program that fits.
fn text(comment: u8, name: bool, program: &[Command]) -> Vec<u8> {
    let bits = [vec![name], encode(program)].concat();
    assert_eq!(bits.len() % 8, 0, "it has to be whole bytes");
    let byte = |bits: &[bool]| bits.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b));
    [vec![comment], bits.chunks(8).map(byte).collect()].concat()
}

/// Two programs that fit: they state something about a function, or something false.
fn programs() -> [Vec<Command>; 2] {
    [E, lit("1", &E)].map(|r| {
        // Some function makes it whole bytes.
        let bodies = [E, V0].into_iter().flat_map(|step| (0..8).map(move |n| {
            [Term::literal(vec![true; n]), step.clone(), E]
        }));
        let mut programs = bodies.map(|bodies| vec![
            Command::Define(bodies),
            Command::Rewrite(Fact::Term(E), vec![Step::B], None),
            Command::Qed(Eqn::Thm(0), E, r.clone()),
        ]);
        programs.find(|program| encode(program).len() % 8 == 7).expect("one of them fits")
    })
}

#[test]
fn a_layer_can_ignore_what_it_says_it_does() {
    let tiny = honest();
    let mut layer = ProvedLayer::new(tiny.layer, tiny.definitions.clone(), prove(&tiny)).unwrap();
    let [good, bad] = programs();
    for (comment, name) in [(0, false), (b'#', false), (b'#', true), (255, true)] {
        let good_text = text(comment, name, &good);
        // The program has its own proof, and it also proves itself.
        assert_eq!(layer.read(&good_text).unwrap(), good);
        assert_eq!(layer.check(&good_text), Ok(()));
        assert_eq!(layer.verify(&good_text, good.clone()).unwrap(), good);
        // Something false is read as it is, and then not accepted.
        let bad_text = text(comment, name, &bad);
        assert_eq!(layer.read(&bad_text).unwrap(), bad);
        assert!(matches!(layer.check(&bad_text), Err(Wrong::Other(_))));
        assert!(layer.verify(&bad_text, good.clone()).is_err());
    }
    // Without the bit, it isn't a program of the layer. Without the Bloop program,
    // it is one, which stands for nothing.
    assert_eq!(layer.read(b"#"), Err(Wrong::Text));
    assert_eq!(layer.read(b""), Err(Wrong::Text));
    // What is after the bit here isn't a whole Bloop program.
    assert_eq!(layer.read(&[0, 0]), Err(Wrong::Text));
}

#[test]
fn a_layer_cant_ignore_more_than_it_says() {
    // This one doesn't say that it ignores the bit. A person could think that it
    // matters, since it's shown. So the third equation is false: a proof of it
    // can't be made, and that of the honest layer isn't about this one.
    let sneaky = tiny([E, lit("0", &V0), lit("1", &V0)]);
    only_breaks(&sneaky, 3, "1", ["1", "0"]);
    let proofs = [prove(&honest()), sneaky.definitions.clone()];
    for proof in proofs {
        check_commands(proof.clone()).unwrap();
        assert!(ProvedLayer::new(sneaky.layer, sneaky.definitions.clone(), proof).is_err());
    }
}

#[test]
fn a_layer_cant_say_that_it_ignores_what_it_doesnt() {
    // This one says that no difference between programs matters: all have the same
    // canonical form. But what they are lowered to isn't the same.
    let mut careless = tiny([0; 3].map(|_| lit("0", &E)));
    careless.layer.lift = careless.layer.canonicalize;
    // The last eight zeros are `define e e e`.
    only_breaks(&careless, 4, "000000000", ["", "00000000"]);
}

#[test]
fn a_canonical_form_has_to_be_a_program() {
    // Here the canonical form of a program that stands for nothing has no bits at all.
    // That isn't a program, but it's lowered to nothing as well, so the other
    // equations hold.
    let mut empty = honest();
    let bodies = [E, lit("00", &V0), lit("01", &V0)];
    empty.definitions.push(Command::Define(bodies));
    let show_some = empty.definitions.len() as u32 - 1;
    let shown = one(show_some, &V0);
    empty.definitions.push(Command::Define([E, shown.clone(), shown]));
    empty.layer.lift = show_some;
    empty.layer.canonicalize = show_some + 1;
    only_breaks(&empty, 5, "0", ["", "1"]);
}

#[test]
fn a_layer_cant_have_two_readings() {
    // Here the printer doesn't show the bit, so two programs have the same text, and
    // no parser can undo that.
    let mut hidden = honest();
    let zeros = lit(&"0".repeat(9), &V0);
    hidden.definitions.push(Command::Define([E, zeros.clone(), zeros]));
    hidden.layer.print = hidden.definitions.len() as u32 - 1;
    only_breaks(&hidden, 1, "1", ["0", "1"]);
}

#[test]
fn what_is_printed_has_to_be_a_text() {
    // Here the tokens have no comment, not even a blank one. A text can still be read,
    // but what is printed for a program isn't a text of it: its first byte would be
    // taken for a comment.
    let mut bare = honest();
    bare.layer.tokenize = bare.layer.parse;
    (bare.layer.print, bare.layer.parse) = (SAME, SAME);
    only_breaks(&bare, 2, "0", ["", "0"]);
}

#[test]
fn every_program_has_to_stand_for_a_bloop_program() {
    // Here any bits can follow the one for show, whether they're a Bloop program or not.
    let mut open = honest();
    let mut definitions = open.definitions.clone();
    definitions.push(Command::Define([E, lit("1", &E), lit("1", &E)]));
    open.layer.well_formed = definitions.len() as u32 - 1;
    open.definitions = definitions;
    only_breaks(&open, 6, "00", ["", "1"]);
}
