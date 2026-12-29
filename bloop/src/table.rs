//! A map for large keys that are mostly not found, which takes no look at the
//! keys. It has a hash table that isn't proved, and checks what that says.

use crate::hash::Index;
use std::hash::Hash;
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

pub trait Key: Hash + Eq + Copy {
    /// Whether two keys are the same.
    fn same(&self, other: &Self) -> (same: bool)
        ensures same ==> *self == *other;
}

/// Clearing it keeps the space.
#[derive(Clone)]
#[verifier::external_derive]
pub struct Table<K, V> {
    keys: Vec<K>,
    values: Vec<V>,
    finder: Finder,
}

/// Finds a key's position, or says that it isn't there. Either may be wrong.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
struct Finder(Index);

impl Finder {
    #[verifier::external_body]
    fn new() -> Finder {
        Finder::default()
    }

    #[verifier::external_body]
    fn find<K: Key>(&self, key: &K, keys: &Vec<K>) -> Option<u32> {
        self.0.find(key, keys)
    }

    /// If this is `None`, it expects the key to be added at the end.
    #[verifier::external_body]
    fn find_or_add<K: Key>(&mut self, key: &K, keys: &Vec<K>) -> Option<u32> {
        self.0.find_or_add(key, keys)
    }

    #[verifier::external_body]
    fn clear(&mut self) {
        self.0.clear();
    }
}

impl<K: Key, V: Copy> Table<K, V> {
    pub closed spec fn ok(self) -> bool {
        self.keys@.len() == self.values@.len()
    }

    /// Whether this may give a value for a key.
    pub closed spec fn has(self, key: K, value: V) -> bool {
        exists|i: int| 0 <= i < self.keys@.len() && #[trigger] self.keys@[i] == key
            && self.values@[i] == value
    }

    pub fn new() -> (table: Table<K, V>)
        ensures table.ok(), forall|k: K, v: V| !table.has(k, v),
    {
        Table { keys: Vec::new(), values: Vec::new(), finder: Finder::new() }
    }

    pub fn get(&self, key: &K) -> (value: Option<V>)
        requires self.ok(),
        ensures value matches Some(v) ==> self.has(*key, v),
    {
        let i = self.finder.find(key, &self.keys)? as usize;
        if i < self.keys.len() && key.same(&self.keys[i]) {
            proof { assert(self.keys@[i as int] == *key); }
            Some(self.values[i])
        } else {
            None
        }
    }

    pub fn insert(&mut self, key: K, value: V)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            forall|k: K, v: V| #[trigger] final(self).has(k, v)
                ==> old(self).has(k, v) || (k == key && v == value),
    {
        let found = self.finder.find_or_add(&key, &self.keys);
        let ghost before = *self;
        let mut there = false;
        if let Some(i) = found {
            if (i as usize) < self.keys.len() && key.same(&self.keys[i as usize]) {
                self.values[i as usize] = value;
                there = true;
            }
        }
        if !there {
            self.keys.push(key);
            self.values.push(value);
        }
        proof {
            assert forall|k: K, v: V| #[trigger] self.has(k, v)
                implies old(self).has(k, v) || (k == key && v == value) by {
                let i = choose|i: int| 0 <= i < self.keys@.len() && #[trigger] self.keys@[i] == k
                    && self.values@[i] == v;
                if i < old(self).keys@.len() && old(self).values@[i] == v {
                    assert(old(self).keys@[i] == k);
                }
            }
        }
    }

    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn clear(&mut self)
        ensures final(self).ok(), forall|k: K, v: V| !final(self).has(k, v),
    {
        self.keys.clear();
        self.values.clear();
        self.finder.clear();
    }

    /// Takes out all keys, and the value of each.
    pub fn take(&mut self) -> (r: (Vec<K>, Vec<V>))
        requires old(self).ok(),
        ensures
            final(self).ok(), forall|k: K, v: V| !final(self).has(k, v),
            r.0@.len() == r.1@.len(),
            forall|i: int| 0 <= i < r.0@.len() ==> old(self).has(#[trigger] r.0@[i], r.1@[i]),
    {
        let (mut keys, mut values) = (Vec::new(), Vec::new());
        std::mem::swap(&mut keys, &mut self.keys);
        std::mem::swap(&mut values, &mut self.values);
        self.finder.clear();
        proof {
            assert forall|i: int| 0 <= i < keys@.len()
                implies old(self).has(#[trigger] keys@[i], values@[i]) by {
                assert(old(self).keys@[i] == keys@[i] && old(self).values@[i] == values@[i]);
            }
        }
        (keys, values)
    }
}

/// How many keys each half of a `Recent` has at most.
const RECENT: usize = 1 << 16;

/// A table that only remembers what was used recently. When there's too much, it forgets
/// what wasn't used since it was full before.
#[derive(Clone)]
#[verifier::external_derive]
pub struct Recent<K, V> {
    new: Table<K, V>,
    old: Table<K, V>,
}

impl<K: Key, V: Copy> Recent<K, V> {
    pub closed spec fn ok(self) -> bool {
        self.new.ok() && self.old.ok()
    }

    pub closed spec fn has(self, key: K, value: V) -> bool {
        self.new.has(key, value) || self.old.has(key, value)
    }

    pub fn new() -> (table: Recent<K, V>)
        ensures table.ok(), forall|k: K, v: V| !table.has(k, v),
    {
        Recent { new: Table::new(), old: Table::new() }
    }

    pub fn get(&mut self, key: &K) -> (value: Option<V>)
        requires old(self).ok(),
        ensures
            final(self).ok(), value matches Some(v) ==> old(self).has(*key, v),
            forall|k: K, v: V| #[trigger] final(self).has(k, v) ==> old(self).has(k, v),
    {
        if let Some(value) = self.new.get(key) {
            return Some(value);
        }
        if self.old.len() == 0 {
            return None;
        }
        let value = self.old.get(key)?;
        self.insert(*key, value);
        Some(value)
    }

    pub fn insert(&mut self, key: K, value: V)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            forall|k: K, v: V| #[trigger] final(self).has(k, v)
                ==> old(self).has(k, v) || (k == key && v == value),
    {
        self.new.insert(key, value);
        if self.new.len() >= RECENT {
            std::mem::swap(&mut self.new, &mut self.old);
            self.new.clear();
        }
    }

    /// Takes out all keys, and the value of each.
    pub fn take(&mut self) -> (r: (Vec<K>, Vec<V>))
        requires old(self).ok(),
        ensures
            final(self).ok(), forall|k: K, v: V| !final(self).has(k, v),
            r.0@.len() == r.1@.len(),
            forall|i: int| 0 <= i < r.0@.len() ==> old(self).has(#[trigger] r.0@[i], r.1@[i]),
    {
        let (mut keys, mut values) = self.old.take();
        let (mut more_keys, mut more_values) = self.new.take();
        keys.append(&mut more_keys);
        values.append(&mut more_values);
        (keys, values)
    }
}

} // verus!

impl<K: Key, V: Copy> Default for Recent<K, V> {
    fn default() -> Recent<K, V> {
        Recent::new()
    }
}

impl<K: Key, V: Copy> Default for Table<K, V> {
    fn default() -> Table<K, V> {
        Table::new()
    }
}

impl<K: Key, V: Copy> Table<K, V> {
    /// All keys, with their values.
    pub fn iter(&self) -> impl Iterator<Item = (K, V)> {
        self.keys.iter().copied().zip(self.values.iter().copied())
    }
}
