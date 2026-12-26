//! Bits packed in words: the first bit is the lowest.
//!
//! A word with a marker has up to 63 bits, and a 1 after the last. So no bits
//! is the word 1. A block has 64 bits, and no room for a marker.

#[cfg(verus_only)]
use crate::language::Bits;
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::arithmetic::power2::*;
#[cfg(verus_only)]
use vstd::bits::*;
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::bits::u64_leading_zeros;

verus! {

/// The lowest n bits of v.
pub open spec fn lowest(v: nat, n: nat) -> Bits
    decreases n,
{
    if n == 0 { seq![] } else { seq![v % 2 == 1] + lowest(v / 2, (n - 1) as nat) }
}

/// The bits below v's highest 1, which is the marker.
pub open spec fn marked(v: nat) -> Bits
    decreases v,
{
    if v <= 1 { seq![] } else { seq![v % 2 == 1] + marked(v / 2) }
}

pub proof fn lowest_len(v: nat, n: nat)
    ensures lowest(v, n).len() == n,
    decreases n,
{
    if n > 0 { lowest_len(v / 2, (n - 1) as nat); }
}

/// The lowest i + j bits are the lowest i, and then the next j.
pub proof fn lowest_split(v: nat, i: nat, j: nat)
    ensures lowest(v, i + j) == lowest(v, i) + lowest(v / pow2(i), j),
    decreases i,
{
    lemma2_to64();
    if i == 0 {
        assert(v / 1 == v);
        assert(lowest(v, i) + lowest(v, j) =~= lowest(v, j));
    } else {
        let k = (i - 1) as nat;
        lemma_pow2_unfold(i);
        lemma_pow2_pos(k);
        lowest_split(v / 2, k, j);
        assert((v / 2) / pow2(k) == v / pow2(i)) by {
            vstd::arithmetic::div_mod::lemma_div_denominator(v as int, 2, pow2(k) as int);
        }
        assert(lowest(v, i + j) =~= lowest(v, i) + lowest(v / pow2(i), j));
    }
}

/// Only the lowest n bits of v matter.
pub proof fn lowest_mod(v: nat, n: nat, m: nat)
    requires n <= m,
    ensures lowest(v % pow2(m), n) == lowest(v, n),
    decreases n,
{
    lemma_pow2_pos(m);
    if n > 0 {
        let (k, l) = ((n - 1) as nat, (m - 1) as nat);
        lemma_pow2_unfold(m);
        lemma_pow2_pos(l);
        let r = v % pow2(m);
        assert(r % 2 == v % 2 && r / 2 == (v / 2) % pow2(l)) by {
            vstd::arithmetic::div_mod::lemma_mod_breakdown(v as int, 2, pow2(l) as int);
        }
        lowest_mod(v / 2, k, l);
    }
}

/// n bits in front of a word with a marker.
pub proof fn marked_front(w: nat, n: nat, m: nat)
    requires w < pow2(n), m >= 1,
    ensures marked(w + m * pow2(n)) == lowest(w, n) + marked(m), w + m * pow2(n) >= pow2(n),
    decreases n,
{
    lemma2_to64();
    lemma_pow2_pos(n);
    let v = w + m * pow2(n);
    assert(m * pow2(n) >= pow2(n)) by (nonlinear_arith) requires m >= 1;
    if n == 0 {
        assert(m * 1 == m) by (nonlinear_arith);
        assert(lowest(w, n) + marked(m) =~= marked(m));
    } else {
        let k = (n - 1) as nat;
        lemma_pow2_unfold(n);
        lemma_pow2_pos(k);
        assert(m * pow2(n) == 2 * (m * pow2(k))) by (nonlinear_arith)
            requires pow2(n) == 2 * pow2(k);
        assert(v / 2 == w / 2 + m * pow2(k) && v % 2 == w % 2);
        marked_front(w / 2, k, m);
        assert(marked(v) =~= lowest(w, n) + marked(m));
    }
}

/// A word with a marker, whose highest 1 is bit n, has n bits.
pub proof fn marked_is_lowest(v: nat, n: nat)
    requires pow2(n) <= v < pow2(n + 1),
    ensures marked(v) == lowest(v, n), marked(v).len() == n,
    decreases n,
{
    lemma2_to64();
    lemma_pow2_unfold(n + 1);
    if n > 0 {
        lemma_pow2_unfold(n);
        marked_is_lowest(v / 2, (n - 1) as nat);
    }
    lowest_len(v, n);
}

proof fn leading_zeros(v: u64)
    requires v > 0,
    ensures ({
        let z = u64_leading_zeros(v);
        0 <= z < 64 && pow2((63 - z) as nat) <= v < pow2((64 - z) as nat)
    }),
    decreases v,
{
    lemma2_to64();
    reveal(u64_leading_zeros);
    if v == 1 {
        assert(u64_leading_zeros(0) == 64);
        assert(u64_leading_zeros(1) == u64_leading_zeros(0) - 1);
    } else {
        leading_zeros(v / 2);
        let z = u64_leading_zeros(v / 2);
        assert(z > 0) by {
            if z == 0 { lemma2_to64_rest(); }
        }
        lemma_pow2_unfold((64 - z) as nat);
        lemma_pow2_unfold((65 - z) as nat);
    }
}

/// How many bits a word with a marker has.
pub fn count(word: u64) -> (n: u32)
    requires word > 0,
    ensures n < 64, pow2(n as nat) <= word < pow2(n as nat + 1), n == marked(word as nat).len(),
{
    proof { leading_zeros(word); }
    let n = 63 - word.leading_zeros();
    proof { marked_is_lowest(word as nat, n as nat); }
    n
}

/// A word with a marker, and perhaps a block that comes after its bits.
pub open spec fn both(word: u64, block: Option<u64>) -> Bits {
    marked(word as nat) + match block {
        Some(block) => lowest(block as nat, 64),
        None => seq![],
    }
}

/// The lowest n bits of `front`, and then those of a word with a marker. If
/// there are more than 63, the last 64 become a block.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn join(front: u64, n: u32, word: u64) -> (r: (u64, Option<u64>))
    requires word > 0, n <= 64, front < pow2(n as nat),
    ensures r.0 > 0, both(r.0, r.1) == lowest(front as nat, n as nat) + marked(word as nat),
{
    let m = count(word);
    let more = n + m;
    let ghost all = (front + word * pow2(n as nat)) as nat;
    let ghost (n_, m_) = (n as nat, m as nat);
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        marked_front(front as nat, n_, word as nat);
        lemma_pow2_adds(n_, m_);
        lemma_pow2_adds(n_, m_ + 1);
        lemma_pow2_pos(n_);
        // The highest 1 of all of it is bit n + m.
        assert(pow2(n_ + m_) <= all < pow2(n_ + m_ + 1)) by (nonlinear_arith)
            requires
                all == front + word * pow2(n_),
                front < pow2(n_),
                pow2(m_) <= word < pow2(m_ + 1),
                pow2(n_ + m_) == pow2(n_) * pow2(m_),
                pow2(n_ + m_ + 1) == pow2(n_) * pow2(m_ + 1),
                pow2(n_) > 0;
        marked_is_lowest(all, n_ + m_);
    }
    if more < 64 {
        proof {
            if more < 63 { lemma_pow2_strictly_increases(n_ + m_ + 1, 64); }
            lemma_u64_shl_is_mul(word, n as u64);
        }
        let joined = front + (word << n);
        proof { assert(both(joined, None) =~= marked(all)); }
        return (joined, None);
    }
    let first = more - 64;
    let ghost f = first as nat;
    proof {
        if more < 127 { lemma_pow2_strictly_increases(n_ + m_ + 1, 128); }
        lemma_pow2_adds(64, 64);
        assert(pow2(128) == 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000);
        lemma_u128_shl_is_mul(word as u128, n as u128);
    }
    let whole: u128 = front as u128 + ((word as u128) << n);
    proof {
        assert(whole == all);
        lemma_u128_shr_is_div(whole, first as u128);
        lemma_pow2_pos(f);
        if f < 64 { lemma_pow2_strictly_increases(f, 64); }
        lemma_u128_shl_is_mul(1, first as u128);
        lemma_u128_low_bits_mask_is_mod(whole, f);
        assert(low_bits_mask(f) == (1u128 << (first as u128)) - 1);
        lemma_u64_shl_is_mul(1, first as u64);
    }
    let block = ((whole >> first) % 0x1_0000_0000_0000_0000) as u64;
    let low = whole & ((1u128 << first) - 1);
    let joined = low as u64 + (1u64 << first);
    proof {
        assert(low == all % pow2(f));
        lowest_split(all, f, 64);
        lowest_mod(all / pow2(f), 64, 64);
        marked_front(low as nat, f, 1);
        lowest_mod(all, f, f);
        assert(marked(1) =~= seq![]);
        assert(lowest(low as nat, f) + marked(1) =~= lowest(all, f));
        assert(both(joined, Some(block)) =~= marked(all));
    }
    (joined, Some(block))
}

/// A block after a word's bits, as one number with a marker.
proof fn as_one(word: u64, m: nat, block: u64)
    requires pow2(m) <= word < pow2(m + 1), m < 64,
    ensures ({
        let all = ((word - pow2(m)) + (block + pow2(64)) * pow2(m)) as nat;
        marked(all) == both(word, Some(block)) && pow2(m + 64) <= all < pow2(m + 65)
    }),
{
    lemma2_to64();
    lemma2_to64_rest();
    let (w, b) = ((word - pow2(m)) as nat, (block + pow2(64)) as nat);
    lemma_pow2_unfold(m + 1);
    lemma_pow2_pos(m);
    marked_front(w, m, b);
    // The word's own bits don't need its marker, and neither does the block.
    marked_front(w, m, 1);
    assert(marked(1) =~= seq![]);
    assert(w + 1 * pow2(m) == word) by (nonlinear_arith) requires w == word - pow2(m);
    assert(marked(word as nat) =~= lowest(w, m));
    marked_front(block as nat, 64, 1);
    assert(block + 1 * pow2(64) == b);
    assert(marked(b) =~= lowest(block as nat, 64));
    lemma_pow2_adds(m, 64);
    lemma_pow2_adds(m, 65);
    lemma_pow2_unfold(65);
    assert(pow2(m + 64) <= w + b * pow2(m) < pow2(m + 65)) by (nonlinear_arith)
        requires
            w < pow2(m), pow2(64) <= b < pow2(65), pow2(m) > 0,
            pow2(m + 64) == pow2(m) * pow2(64), pow2(m + 65) == pow2(m) * pow2(65);
}

/// Takes the first n bits off a word and its block: they are the lowest ones of
/// the first result, and the second one has the rest.
pub fn take(word: u64, block: Option<u64>, n: u32) -> (r: Option<(u64, u64)>)
    requires word > 0, n <= 63,
    ensures match r {
        Some((front, rest)) => front < pow2(n as nat) && rest > 0
            // The block may still be whole.
            && both(word, block) == lowest(front as nat, n as nat)
                + if n <= marked(word as nat).len() { both(rest, block) } else { marked(rest as nat) },
        None => both(word, block).len() < n,
    },
{
    let m = count(word);
    let ghost (n_, m_) = (n as nat, m as nat);
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_pos(n_);
    }
    if n <= m {
        proof {
            lemma_u64_shr_is_div(word, n as u64);
            lemma_u64_shl_is_mul(1, n as u64);
            lemma_u64_low_bits_mask_is_mod(word, n_);
            let rest = (word / pow2(n_) as u64) as nat;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(word as int, pow2(n_) as int);
            assert(rest >= 1) by {
                if n < m { lemma_pow2_strictly_increases(n_, m_); }
                vstd::arithmetic::div_mod::lemma_div_non_zero(word as int, pow2(n_) as int);
            }
            assert(word == word % pow2(n_) as u64 + rest * pow2(n_)) by (nonlinear_arith)
                requires word == pow2(n_) * rest + word % pow2(n_) as u64;
            marked_front((word % pow2(n_) as u64) as nat, n_, rest);
        }
        let (front, rest) = (word & ((1u64 << n) - 1), word >> n);
        proof {
            assert(both(word, block) =~= lowest(front as nat, n_) + both(rest, block));
        }
        return Some((front, rest));
    }
    let block = match block {
        Some(block) => block,
        None => return None,
    };
    proof {
        as_one(word, m_, block);
        lemma_u64_shl_is_mul(1, m as u64);
        if m < 63 { lemma_pow2_strictly_increases(m_ + 65, 128); }
        lemma_pow2_adds(64, 64);
        assert(pow2(128) == 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000);
        assert((block + pow2(64)) * pow2(m_) < pow2(128));
        lemma_u128_shl_is_mul((block + pow2(64)) as u128, m as u128);
    }
    let all: u128 = (word - (1u64 << m)) as u128 + ((block as u128 + 0x1_0000_0000_0000_0000) << m);
    proof {
        lemma_u128_shr_is_div(all, n as u128);
        lemma_u128_shl_is_mul(1, n as u128);
        lemma_u128_low_bits_mask_is_mod(all, n_);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(all as int, pow2(n_) as int);
        let rest = all as nat / pow2(n_);
        let front = all as nat % pow2(n_);
        // What is left has at most 64 bits and its marker, less at least one.
        lemma_pow2_adds(n_, (m_ + 65 - n_) as nat);
        assert(rest < pow2((m_ + 65 - n_) as nat)) by (nonlinear_arith)
            requires
                all < pow2(m_ + 65), all == pow2(n_) * rest + front,
                pow2(m_ + 65) == pow2(n_) * pow2((m_ + 65 - n_) as nat), pow2(n_) > 0;
        if m_ + 65 - n_ < 64 { lemma_pow2_strictly_increases((m_ + 65 - n_) as nat, 64); }
        lemma_pow2_strictly_increases(n_, m_ + 64);
        assert(rest >= 1) by {
            vstd::arithmetic::div_mod::lemma_div_non_zero(all as int, pow2(n_) as int);
        }
        assert(all as nat == front + rest * pow2(n_)) by (nonlinear_arith)
            requires all == pow2(n_) * rest + front;
        marked_front(front, n_, rest);
        if n < 64 { lemma_pow2_strictly_increases(n_, 64); }
    }
    let (front, rest) = (all & ((1u128 << n) - 1), all >> n);
    Some((front as u64, rest as u64))
}

/// A block's first bit, and the others in a word with a marker.
pub fn first_of_block(block: u64) -> (r: (bool, u64))
    ensures r.1 > 0, lowest(block as nat, 64) == seq![r.0] + marked(r.1 as nat),
{
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        marked_front(block as nat / 2, 63, 1);
        assert(marked(1) =~= seq![]);
        assert(lowest(block as nat / 2, 63) + marked(1) =~= lowest(block as nat / 2, 63));
    }
    (block % 2 == 1, block / 2 + 0x8000_0000_0000_0000)
}

/// Up to 64 bits as a word, without a marker.
pub fn from_bits(bits: &[bool], from: usize, n: u32) -> (word: u64)
    requires n <= 64, from + n <= bits@.len(), from + n <= usize::MAX,
    ensures word < pow2(n as nat), lowest(word as nat, n as nat) == bits@.subrange(from as int, from + n),
{
    let mut word: u64 = 0;
    let mut i = n;
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        assert(bits@.subrange(from + n, from + n) =~= seq![]);
    }
    while i > 0
        invariant
            i <= n <= 64,
            from + n <= bits@.len(),
            from + n <= usize::MAX,
            word < pow2((n - i) as nat),
            lowest(word as nat, (n - i) as nat) == bits@.subrange(from + i, from + n),
        decreases i,
    {
        i -= 1;
        let b = bits[from + i as usize];
        proof {
            lemma2_to64();
            lemma2_to64_rest();
            lemma_pow2_unfold((n - i) as nat);
            if n - i < 64 { lemma_pow2_strictly_increases((n - i) as nat, 64); }
        }
        let ghost before = word;
        word = word * 2 + b as u64;
        proof {
            assert(word / 2 == before && (word % 2 == 1) == b);
            assert(lowest(word as nat, (n - i) as nat) =~= seq![b] + lowest(before as nat, (n - i - 1) as nat));
            assert(bits@.subrange(from + i, from + n)
                =~= seq![b] + bits@.subrange(from + i + 1, from + n));
        }
    }
    word
}

/// Adds the lowest n bits of a word to some bits.
pub fn push_bits(bits: &mut Vec<bool>, word: u64, n: u32)
    requires n <= 64,
    ensures final(bits)@ == old(bits)@ + lowest(word as nat, n as nat),
{
    let mut rest = word;
    let mut i = 0;
    proof { assert(old(bits)@ + lowest(word as nat, n as nat) =~= bits@ + lowest(rest as nat, n as nat)); }
    while i < n
        invariant
            i <= n <= 64,
            old(bits)@ + lowest(word as nat, n as nat) == bits@ + lowest(rest as nat, (n - i) as nat),
        decreases n - i,
    {
        let ghost (before, w) = (bits@, rest as nat);
        bits.push(rest % 2 == 1);
        rest = rest / 2;
        proof {
            assert(before + lowest(w, (n - i) as nat)
                =~= bits@ + lowest(rest as nat, (n - i - 1) as nat));
        }
        i += 1;
    }
    proof { assert(bits@ + lowest(rest as nat, 0) =~= bits@); }
}

} // verus!
