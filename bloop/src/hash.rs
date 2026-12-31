//! A fast hash function for small keys made of integers.
//!
//! The checker's tables are keyed by a few integers each, for which Rust's
//! default hash function is needlessly slow. A poor hash could only make a
//! table slow, never wrong.

use std::borrow::Borrow;
use std::hash::{BuildHasherDefault, Hash, Hasher};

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

/// Finds items of a list by value: a hash table of their positions.
///
/// It keeps only a position and part of a hash for each item, so it is far
/// smaller than a map from the items themselves, and is searched mostly
/// without looking at the list. What it finds is always compared with the
/// list, so a mistake here could only fail to find an item.
#[derive(Clone, Default)]
pub struct Index {
    /// Each slot has part of an item's hash, and its position plus 1, or 0 if
    /// the slot is free. An item is in the first free slot from the one its
    /// hash picks. The number of slots is a power of two, or zero.
    slots: Vec<(u32, u32)>,
    items: usize,
    /// How often it was used.
    pub asked: u64,
}

impl Index {
    /// The position of `item` in `list`. If it isn't there, adds it as the
    /// next one, which the caller has to push, and gives `None`.
    pub fn find_or_add<T: Hash + Eq>(&mut self, item: &T, list: &[impl Borrow<T>]) -> Option<u32> {
        self.find_or_add_with(item, list.len(), |i| list[i as usize].borrow() == item)
    }

    /// The same for any kind of list, with this many items. `is_it` says if one is the item.
    pub fn find_or_add_with(
        &mut self, item: &impl Hash, count: usize, is_it: impl Fn(u32) -> bool,
    ) -> Option<u32> {
        self.asked += 1;
        // Half of the slots stay free, so that a search is short.
        if self.slots.len() <= 2 * self.items {
            let slots = vec![(0, 0); (2 * self.slots.len()).max(16)];
            for (hash, position) in std::mem::replace(&mut self.slots, slots) {
                if position != 0 {
                    let free = self.search(hash, |_| false).expect_err("nothing matches");
                    self.slots[free] = (hash, position);
                }
            }
        }
        let hash = hash(item);
        match self.search(hash, is_it) {
            Ok(position) => Some(position),
            Err(free) => {
                let position = u32::try_from(count).ok().and_then(|n| n.checked_add(1));
                self.slots[free] = (hash, position.expect("fewer than 2^32 - 1 items"));
                self.items += 1;
                None
            }
        }
    }

    /// The position of `item` in `list`, if it's there.
    pub fn find<T: Hash + Eq>(&self, item: &T, list: &[impl Borrow<T>]) -> Option<u32> {
        if self.items == 0 {
            return None;
        }
        self.search(hash(item), |position| list[position as usize].borrow() == item).ok()
    }

    /// The position with this hash for which `is` holds, or a free slot for it.
    fn search(&self, hash: u32, is: impl Fn(u32) -> bool) -> Result<u32, usize> {
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            match self.slots[slot] {
                (_, 0) => return Err(slot),
                (other, position) if other == hash && is(position - 1) => return Ok(position - 1),
                _ => slot = (slot + 1) & mask,
            }
        }
    }

    /// Removes every item, but keeps the space.
    pub fn clear(&mut self) {
        self.slots.fill((0, 0));
        self.items = 0;
    }
}

fn hash(item: &impl Hash) -> u32 {
    let mut hasher = Mixer::default();
    item.hash(&mut hasher);
    // The low bits, which pick the slot, are the best mixed (see `finish`).
    hasher.finish() as u32
}

/// How often some keys were seen lately, without having them. Each place has part of a key's
/// hash, and how often that was seen since another key took the place.
#[derive(Clone)]
pub struct Counts {
    places: Vec<u32>,
}

impl Default for Counts {
    fn default() -> Counts {
        Counts::new()
    }
}

impl Counts {
    /// How many places there are, which is a power of two.
    const SIZE: usize = 1 << 16;

    pub fn new() -> Counts {
        Counts { places: vec![0; Counts::SIZE] }
    }

    /// Counts a key once more, and gives its count.
    pub fn see(&mut self, key: &impl Hash) -> u8 {
        let mut mixer = Mixer::default();
        key.hash(&mut mixer);
        // The highest bits depend on all others: 16 for the place, and 24 to tell keys apart.
        let hash = mixer.finish();
        let place = &mut self.places[(hash >> 48) as usize % Counts::SIZE];
        let tag = (hash >> 24) as u32 & 0xff_ffff;
        let count = if *place >> 8 == tag { (*place as u8).saturating_add(1) } else { 1 };
        *place = tag << 8 | u32::from(count);
        count
    }
}

/// A set that only has parts of its keys' hashes. With very many keys, it may say of others
/// too that they are in it.
#[derive(Clone, Default)]
pub struct Sketch {
    /// Empty until there is a first key.
    bits: Vec<u64>,
}

impl Sketch {
    /// How many bits there are, which is a power of two.
    const SIZE: usize = 1 << 22;

    fn place(key: &impl Hash) -> (usize, u64) {
        let mut mixer = Mixer::default();
        key.hash(&mut mixer);
        // The highest bits depend on all others.
        let n = (mixer.finish() >> 32) as usize % Sketch::SIZE;
        (n / 64, 1 << (n % 64))
    }

    pub fn add(&mut self, key: &impl Hash) {
        if self.bits.is_empty() {
            self.bits = vec![0; Sketch::SIZE / 64];
        }
        let (word, bit) = Sketch::place(key);
        self.bits[word] |= bit;
    }

    pub fn has(&self, key: &impl Hash) -> bool {
        let (word, bit) = Sketch::place(key);
        !self.bits.is_empty() && self.bits[word] & bit != 0
    }
}
