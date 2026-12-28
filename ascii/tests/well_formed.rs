//! Whether the layer's `well_formed` agrees with the decoder in Rust. It's proved that
//! it agrees with the printer, but nothing in Bloop can be about the decoder.

use bloop::{Runner, decode, encode};
use bloop_ascii::{LAYER, definitions, parse, symbols::INDEX_BITS};

struct Layer(Runner);

impl Layer {
    fn new() -> Layer {
        Layer(Runner::new(&definitions()).unwrap())
    }

    fn accepts(&mut self, bits: &[bool]) -> bool {
        let answer = self.0.call(LAYER.well_formed, bits.to_vec()).unwrap();
        assert!(answer.is_empty() || answer == [true]);
        !answer.is_empty()
    }
}

/// Whether the checker's decoder reads these bits.
fn decodes(bits: &[bool]) -> bool {
    decode(bits).is_ok()
}

#[test]
fn every_short_bitstring_is_read_as_the_checker_does() {
    let mut layer = Layer::new();
    let mut accepted = 0;
    for len in 0..=14 {
        for word in 0..1u32 << len {
            let bits: Vec<bool> = (0..len).map(|i| word >> i & 1 == 1).collect();
            assert_eq!(layer.accepts(&bits), decodes(&bits), "{bits:?}");
            accepted += u32::from(decodes(&bits));
        }
    }
    assert!(accepted > 500, "only {accepted} are well-formed");
}

#[test]
fn long_indices_are_read_as_the_checker_does() {
    // `define vN e e`, for numbers N of about 32 bits.
    let mut layer = Layer::new();
    for bits in 0..40 {
        let power = [vec![false; bits], vec![true]].concat();
        for numeral in [vec![true; bits], vec![false; bits], power] {
            let index = numeral.iter().flat_map(|&b| [true, b]).chain([false]);
            let start = [false, false, true, false].into_iter();
            let program: Vec<bool> = start.chain(index).chain([false; 4]).collect();
            let ok = numeral.len() <= INDEX_BITS && numeral.last() != Some(&false);
            assert_eq!((layer.accepts(&program), decodes(&program)), (ok, ok), "{numeral:?}");
        }
    }
}

#[test]
fn damaged_programs_are_read_as_the_checker_does() {
    // One of every command, with every kind of fact, equation, and term.
    let sample = "\
define e 01 1.v205
rewrite f12 0 e BS f3@1
rewrite f4@0 A
rewrite t7 BA t10
induct f1 v1 f0 1.f9 e v1 e t0 f2@e 0
qed t3 e 10
";
    let bits = encode(&parse(sample).unwrap());
    let mut layer = Layer::new();
    assert!(layer.accepts(&bits));
    let mut accepted = 0;
    for i in 0..bits.len() {
        // Cut off, or with a bit flipped, dropped, or added.
        let (before, after) = (&bits[..i], &bits[i + 1..]);
        for middle in [&[!bits[i]][..], &[], &[bits[i], false], &[bits[i], true]] {
            let bits = [before, middle, after].concat();
            assert_eq!(layer.accepts(&bits), decodes(&bits), "at bit {i}, {middle:?}");
            accepted += usize::from(decodes(&bits));
        }
        assert_eq!(layer.accepts(before), decodes(before), "cut at bit {i}");
    }
    assert!(accepted > 0 && accepted < 4 * bits.len(), "{accepted} are well-formed");
}
