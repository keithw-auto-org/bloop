//! Bloop's own functions, as the lowest layer. That `WELL_FORMED` agrees with the decoder
//! is proved in Verus. These tests would show if that weren't about the code that runs.

use bloop::{Checker, Command, Runner, WELL_FORMED, decode, definitions, encode};

/// Whether both say that these bits are a program.
fn is_program(bloop: &mut Runner, bits: &[bool]) -> bool {
    let answer = bloop.call(WELL_FORMED, bits.to_vec()).unwrap();
    assert_eq!(!answer.is_empty(), decode(bits).is_ok(), "{bits:?}");
    !answer.is_empty()
}

fn runner() -> Runner {
    Runner::new(&definitions()).unwrap()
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
