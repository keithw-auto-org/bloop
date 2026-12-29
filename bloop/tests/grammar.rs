//! Bloop's own functions, as the lowest layer. That `WELL_FORMED` agrees with the decoder
//! is proved in Verus. These tests would show if that weren't about the code that runs.

use bloop::{Checker, Command, Runner, SAME, Term, WELL_FORMED, decode, definitions, encode};

/// Whether these bits are a program. This asks three times: the decoder, a runner, which
/// uses the decoder since that is proved to be right, and the grammar itself, by unfolding
/// its definitions.
fn is_program(bloop: &mut Bloop, bits: &[bool]) -> bool {
    let answer = bloop.runner.call(WELL_FORMED, bits.to_vec()).unwrap();
    assert_eq!(answer, if decode(bits).is_ok() { vec![true] } else { vec![] }, "{bits:?}");
    let call = Term::call(WELL_FORMED, Term::literal(bits.to_vec()), Term::e());
    assert_eq!(bloop.checker.normalize(&call).unwrap(), Term::literal(answer.clone()), "{bits:?}");
    !answer.is_empty()
}

struct Bloop {
    runner: Runner,
    checker: Checker,
}

fn runner() -> Bloop {
    let mut checker = Checker::new();
    definitions().iter().for_each(|command| checker.run(command).unwrap());
    Bloop { runner: Runner::new(&definitions()).unwrap(), checker }
}

#[test]
fn they_are_functions() {
    let mut checker = Checker::new();
    for command in definitions() {
        assert!(matches!(command, Command::Define(_)));
        checker.run(&command).unwrap();
    }
    assert_eq!(definitions().len() as u32, WELL_FORMED + 1);
}

#[test]
fn every_short_string() {
    let mut bloop = runner();
    let mut programs = 0;
    for length in 0..=14 {
        for n in 0..1u32 << length {
            let bits: Vec<bool> = (0..length).map(|i| n >> i & 1 == 1).collect();
            programs += u32::from(is_program(&mut bloop, &bits));
        }
    }
    assert!(programs > 100, "{programs}");
}

#[test]
fn programs_with_one_mistake() {
    // These functions are a program too, with every kind of term.
    let bits = encode(&definitions()[..12]);
    let mut bloop = runner();
    assert!(is_program(&mut bloop, &bits));
    for i in 0..bits.len() {
        is_program(&mut bloop, &bits[..i]);
        let mut changed = bits.clone();
        changed[i] ^= true;
        is_program(&mut bloop, &changed);
        changed.remove(i);
        is_program(&mut bloop, &changed);
    }
}

#[test]
fn indices_at_the_limit() {
    // `define vN e e`, where N has this many bits, the last of them a 1 or not.
    let mut bloop = runner();
    for length in 0..40 {
        for last in [false, true] {
            let digits = (1..=length).flat_map(|i| [true, i == length && last || i % 3 == 0]);
            let mut bits = vec![false, false, true, false];
            bits.extend(digits);
            bits.extend([false; 5]);
            is_program(&mut bloop, &bits);
        }
    }
}

#[test]
fn other_definitions_are_run() {
    // With one other body anywhere, these aren't Bloop's own functions, and what is proved
    // about those doesn't count.
    for n in [0, 9, 28, WELL_FORMED as usize] {
        let mut other = definitions();
        let Command::Define(bodies) = &mut other[n] else { panic!("they are all definitions") };
        bodies[0] = Term::literal(vec![false]);
        assert!(!Runner::new(&other).unwrap().is_on_bloop(), "{n}");
    }
    // A `same` and a `well_formed` that say something else.
    let mut other = definitions();
    let always = |bits: Vec<bool>| Command::Define([(); 3].map(|_| Term::literal(bits.clone())));
    other[SAME as usize] = always(vec![true, false]);
    other[WELL_FORMED as usize] = always(vec![false]);
    let mut runner = Runner::new(&other).unwrap();
    assert_eq!(runner.call(SAME, vec![true]).unwrap(), [true, false]);
    assert_eq!(runner.call(WELL_FORMED, vec![true]).unwrap(), [false]);
}
