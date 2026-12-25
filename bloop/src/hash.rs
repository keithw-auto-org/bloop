//! A fast hash function for small keys made of integers.
//!
//! The checker's tables are keyed by a few integers each, for which Rust's
//! default hash function is needlessly slow. A poor hash could only make a
//! table slow, never wrong.

use std::borrow::Borrow;
use std::hash::{BuildHasherDefault, Hash, Hasher};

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
}

impl Index {
    /// The position of `item` in `list`. If it isn't there, adds it as the
    /// next one, which the caller has to push, and gives `None`.
    pub fn find_or_add<T: Hash + Eq>(&mut self, item: &T, list: &[impl Borrow<T>]) -> Option<u32> {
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
        match self.search(hash, |position| list[position as usize].borrow() == item) {
            Ok(position) => Some(position),
            Err(free) => {
                let position = u32::try_from(list.len()).ok().and_then(|n| n.checked_add(1));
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

/// A map that uses an `Index`, for large keys that are mostly not found, which
/// takes no look at the keys. Clearing it keeps the space.
#[derive(Clone)]
pub struct Table<K, V> {
    keys: Vec<K>,
    values: Vec<V>,
    index: Index,
}

impl<K, V> Default for Table<K, V> {
    fn default() -> Table<K, V> {
        Table { keys: Vec::new(), values: Vec::new(), index: Index::default() }
    }
}

impl<K: Hash + Eq, V: Copy> Table<K, V> {
    pub fn get(&self, key: &K) -> Option<V> {
        self.index.find(key, &self.keys).map(|i| self.values[i as usize])
    }

    pub fn insert(&mut self, key: K, value: V) {
        match self.index.find_or_add(&key, &self.keys) {
            Some(i) => self.values[i as usize] = value,
            None => {
                self.keys.push(key);
                self.values.push(value);
            }
        }
    }

    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn clear(&mut self) {
        self.keys.clear();
        self.values.clear();
        self.index.clear();
    }

    /// Replaces each entry with what `change` gives, or drops it.
    pub fn change(&mut self, change: impl Fn(K, V) -> Option<(K, V)>) {
        let (keys, values) = (std::mem::take(&mut self.keys), std::mem::take(&mut self.values));
        self.index.clear();
        for (key, value) in keys.into_iter().zip(values).filter_map(|(k, v)| change(k, v)) {
            self.insert(key, value);
        }
    }
}
