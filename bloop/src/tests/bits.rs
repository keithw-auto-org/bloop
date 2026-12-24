//! Packed bitstrings: short ones inline, long ones in shared buffers.

use crate::Bits;

fn bits(s: &str) -> Bits {
    s.bytes().map(|b| b == b'1').collect()
}

fn text(b: &Bits) -> String {
    b.iter().map(|b| if b { '1' } else { '0' }).collect()
}

/// A string of `n` bits with an irregular pattern.
fn pattern(n: usize) -> String {
    (0..n).map(|i| if (i * 7 + i / 3) % 5 < 2 { '1' } else { '0' }).collect()
}

#[test]
fn round_trips_at_every_length_around_the_word_boundary() {
    for n in [0, 1, 2, 63, 64, 65, 66, 127, 128, 129, 200] {
        let s = pattern(n);
        assert_eq!(text(&bits(&s)), s);
        assert_eq!(bits(&s).len(), n);
    }
}

#[test]
fn suffix_and_drop_cross_the_word_boundary() {
    let s = pattern(130);
    let b = bits(&s);
    for n in 0..=130 {
        assert_eq!(text(&b.drop(n)), s[n..], "dropping {n}");
        assert_eq!(b.drop(n), bits(&s[n..]), "dropping {n}, compared");
    }
}

#[test]
fn push_front_extends_or_copies() {
    // Two strings extending one long string must not disturb each other.
    let base = bits(&pattern(100));
    let a = base.push_front(true);
    let b = base.push_front(false);
    assert_eq!(text(&a), format!("1{}", pattern(100)));
    assert_eq!(text(&b), format!("0{}", pattern(100)));
    assert_eq!(text(&base), pattern(100));
    // Extending the newest string again, and an older one.
    let aa = a.push_front(false);
    let a2 = a.push_front(true);
    assert_eq!(text(&aa), format!("01{}", pattern(100)));
    assert_eq!(text(&a2), format!("11{}", pattern(100)));
    // Growing a short string past 64 bits.
    let mut grown = Bits::default();
    let s = pattern(150);
    for c in s.bytes().rev() {
        grown = grown.push_front(c == b'1');
    }
    assert_eq!(text(&grown), s);
}

#[test]
fn equality() {
    for n in [0, 5, 64, 65, 129] {
        let s = pattern(n);
        assert_eq!(bits(&s), bits(&s));
        if n > 0 {
            let mut t = s.clone().into_bytes();
            t[n / 2] ^= 1;
            assert_ne!(bits(&s), bits(std::str::from_utf8(&t).unwrap()));
            assert_ne!(bits(&s), bits(&s[1..]));
        }
    }
    // Equal strings reached in different ways.
    let long = bits(&pattern(140));
    assert_eq!(long.drop(80), bits(&pattern(140)[80..]));
    assert_eq!(bits("0110").concat(&bits("01")), bits("011001"));
    assert!(bits("011001").starts_with(&bits("0110")));
    assert!(!bits("011001").starts_with(&bits("0111")));
}
