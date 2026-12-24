//! A fast hash function for small keys made of integers.
//!
//! The checker's tables are keyed by a few integers each, for which Rust's
//! default hash function is needlessly slow. A poor hash could only make a
//! table slow, never wrong.

use std::hash::{BuildHasherDefault, Hasher};

pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Mixer>>;
pub type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<Mixer>>;

/// Mixes in each integer by rotating, xoring, and multiplying by an odd constant.
#[derive(Default)]
pub struct Mixer(u64);

impl Hasher for Mixer {
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(n.into());
    }

    fn write_u8(&mut self, n: u8) {
        self.write_u64(n.into());
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn write_isize(&mut self, n: isize) {
        self.write_u64(n as u64);
    }

    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u8(b));
    }

    fn finish(&self) -> u64 {
        // The table uses the low bits, which multiplying mixes least.
        self.0.rotate_left(26)
    }
}
