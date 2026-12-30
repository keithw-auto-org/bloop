//! The functions of named text, compared with a simple version in Rust.

mod model;

use bloop::{Runner, Wrong, encode, read_text};
use bloop_named_text::functions::*;
use bloop_named_text::{LAYER, definitions};
use model::Rng;

fn bits(text: &[u8]) -> Vec<bool> {
    text.iter().flat_map(|b| (0..8).map(move |i| b >> i & 1 == 1)).collect()
}

fn text(bits: &[bool]) -> Vec<u8> {
    assert_eq!(bits.len() % 8, 0);
    bits.chunks(8).map(|c| c.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b))).collect()
}

fn runner() -> Runner {
    Runner::new(&definitions()).unwrap()
}

#[test]
fn random_programs() {
    let (mut bloop, mut rng) = (runner(), Rng(0x5eed));
    for n in 0..400 {
        let named = rng.named(1 + n % 12);
        let (tokens, program) = named.write();
        let mut call = |f, x: &[bool]| bloop.call(f, x.to_vec()).unwrap();
        assert_eq!(String::from_utf8(text(&call(NAMED_PRINT, &program))).unwrap(), tokens);
        assert!(!call(NAMED_WELL_FORMED, &program).is_empty(), "{tokens}");
        let lowered = encode(&named.program);
        assert_eq!(call(NAMED_LOWER, &program), lowered);
        let canonical = named.canonical().write().1;
        assert_eq!(call(NAMED_CANONICALIZE, &program), canonical);
        assert_eq!(call(NAMED_LIFT, &lowered), canonical);
        assert!(!call(NAMED_WELL_FORMED, &canonical).is_empty());
        // Reading it, however it's laid out.
        for text in [tokens.clone(), rng.laid_out(&tokens)] {
            assert_eq!(model::tokenize(text.as_bytes()), tokens.as_bytes());
            let read = read_text(&mut bloop, LAYER, text.as_bytes());
            assert_eq!(read, Ok((program.clone(), named.program.clone())), "{text}");
        }
    }
}

#[test]
fn texts_with_a_mistake() {
    let (mut bloop, mut rng) = (runner(), Rng(0xbad));
    let mut accepted = 0;
    for n in 0..2500 {
        let mut changed = rng.named(1 + n % 5).write().0.into_bytes();
        for _ in 0..1 + rng.below(2) {
            if changed.is_empty() {
                break;
            }
            let i = rng.below(changed.len());
            match rng.below(4) {
                0 => drop(changed.remove(i)),
                1 => changed.insert(i, rng.pick(b" ()#@.eftv019SAB\n\0\xff")),
                2 => changed[i] = rng.pick(b" ()#@.eftv019SAB\n\0\xff"),
                _ => {
                    // Leave out a word, or have one twice.
                    let mut words: Vec<_> = changed.split_inclusive(|&c| c == b' ').collect();
                    let i = rng.below(words.len());
                    if rng.below(2) == 0 {
                        words.remove(i);
                    } else {
                        words.insert(i, words[i]);
                    }
                    changed = words.concat();
                }
            }
        }
        let tokens = model::tokenize(&changed);
        assert_eq!(text(&bloop.call(NAMED_TOKENIZE, bits(&changed)).unwrap()), tokens);
        let expected = String::from_utf8(tokens).ok().and_then(|tokens| model::parse(&tokens));
        let expected = expected.map(|named| (named.write().1, named.program)).ok_or(Wrong::Text);
        accepted += usize::from(expected.is_ok());
        let shown = String::from_utf8_lossy(&changed);
        assert_eq!(read_text(&mut bloop, LAYER, &changed), expected, "{shown}");
    }
    assert!((250..2250).contains(&accepted), "{accepted}");
}

#[test]
fn the_six_equations() {
    // For programs with some bits changed, which no text would give. If one is still
    // well-formed, all six have to be true of it.
    let (mut bloop, mut rng) = (runner(), Rng(0xe9));
    let mut count = 0;
    for n in 0..2500 {
        let mut program = rng.named(1 + n % 4).write().1;
        for _ in 0..rng.below(4) {
            if program.is_empty() {
                break;
            }
            let i = rng.below(program.len());
            match rng.below(3) {
                0 => drop(program.remove(i)),
                1 => program.insert(i, rng.below(2) == 1),
                _ => program[i] ^= true,
            }
        }
        let mut call = |f, x: &[bool]| bloop.call(f, x.to_vec()).unwrap();
        if call(NAMED_WELL_FORMED, &program).is_empty() {
            continue;
        }
        count += 1;
        let printed = call(NAMED_PRINT, &program);
        assert_eq!(call(NAMED_PARSE, &printed), program);
        assert_eq!(call(NAMED_TOKENIZE, &printed), printed);
        let (canonical, lowered) = (call(NAMED_CANONICALIZE, &program), call(NAMED_LOWER, &program));
        assert_eq!(canonical, call(NAMED_LIFT, &lowered));
        assert_eq!(call(NAMED_LOWER, &canonical), lowered);
        assert!(!call(NAMED_WELL_FORMED, &canonical).is_empty());
        assert!(bloop::decode(&lowered).is_ok());
    }
    assert!((600..2400).contains(&count), "{count}");
}
