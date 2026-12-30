//! A map for large keys that are mostly not found, which takes no look at the
//! keys. It has a hash table that isn't proved, and checks what that says.

use crate::hash::{Index, Sketch};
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

/// How many keys each half of a `Recent` has at first, at most.
const RECENT: usize = 1 << 15;

/// Which keys were forgotten. This only decides when to make more room.
#[verifier::external_body]
#[derive(Clone)]
#[verifier::external_derive]
struct Forgotten(Sketch);

impl Forgotten {
    #[verifier::external_body]
    fn new() -> Forgotten {
        Forgotten(Sketch::default())
    }

    #[verifier::external_body]
    fn add_all<K: Key>(&mut self, keys: &Vec<K>) {
        keys.iter().for_each(|key| self.0.add(key));
    }

    #[verifier::external_body]
    fn has<K: Key>(&self, key: &K) -> bool {
        self.0.has(key)
    }
}

/// A table that only remembers what was used recently. When there's too much, it forgets
/// what wasn't used since it was full before.
///
/// What is forgotten may be needed again. In a computation with many levels, that could
/// happen at each of them, and double the work each time. So this counts the keys that are
/// added again after that, which means that something was done twice. If those are as many as each
/// half has room for, that gets twice as large. If something needs n keys at once, there
/// is room for them after a few times n of these. From then on, nothing is done twice,
/// until `restart`. And if nothing is ever needed again, this stays small.
#[derive(Clone)]
#[verifier::external_derive]
pub struct Recent<K, V> {
    new: Table<K, V>,
    old: Table<K, V>,
    limit: usize,
    forgotten: Forgotten,
    /// How many of those were added again.
    again: usize,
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
        Recent { new: Table::new(), old: Table::new(), limit: RECENT, forgotten: Forgotten::new(), again: 0 }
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
        self.keep(*key, value);
        Some(value)
    }

    pub fn insert(&mut self, key: K, value: V)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            forall|k: K, v: V| #[trigger] final(self).has(k, v)
                ==> old(self).has(k, v) || (k == key && v == value),
    {
        if self.forgotten.has(&key) {
            self.again = self.again.saturating_add(1);
            if self.again >= self.limit {
                self.again = 0;
                self.limit = self.limit.saturating_mul(2);
            }
        }
        self.keep(key, value);
    }

    /// Adds a key, whether it's for the first time or not.
    fn keep(&mut self, key: K, value: V)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            forall|k: K, v: V| #[trigger] final(self).has(k, v)
                ==> old(self).has(k, v) || (k == key && v == value),
    {
        self.new.insert(key, value);
        if self.new.len() >= self.limit {
            self.forget_old();
        }
    }

    /// Forgets the old half, and makes the new one old. This leaves no unused memory, since
    /// the next half may be much smaller.
    fn forget_old(&mut self)
        requires old(self).new.ok(),
        ensures
            final(self).new.ok(), final(self).old == old(self).new,
            forall|k: K, v: V| !final(self).new.has(k, v),
    {
        self.forgotten.add_all(&self.old.keys);
        let mut half = Table::new();
        std::mem::swap(&mut self.new, &mut half);
        self.old = half;
    }

    /// Goes back to the room that there was at first. What was used last is kept until that
    /// is full, since what comes next may need it. If the new half was only just started,
    /// that's in the old one, so then that stays too.
    pub fn restart(&mut self)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            forall|k: K, v: V| #[trigger] final(self).has(k, v) ==> old(self).has(k, v),
    {
        if self.limit > RECENT {
            if self.new.len() >= RECENT {
                self.forget_old();
            }
            self.limit = RECENT;
            self.again = 0;
            self.forgotten = Forgotten::new();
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::{Pair, Store};
    use crate::Term;

    #[test]
    fn recent_keys_get_room_when_they_are_needed() {
        // This needs more keys at once than there is room for at first, again and again. If
        // the room never grew, it wouldn't find a single one.
        let mut store = Store::new();
        let id = |n: usize, store: &mut Store| {
            store.add(&Term::literal((0..20).map(|i| n >> i & 1 == 1).collect()))
        };
        let count = 3 * RECENT;
        let ids: Vec<_> = (0..count).map(|n| id(n, &mut store)).collect();
        let mut recent: Recent<Pair, usize> = Recent::new();
        let mut missing = Vec::new();
        for _ in 0..12 {
            missing.push(0);
            for (n, &id) in ids.iter().enumerate() {
                match recent.get(&Pair(id, id)) {
                    Some(value) => assert_eq!(value, n),
                    None => {
                        *missing.last_mut().unwrap() += 1;
                        recent.insert(Pair(id, id), n);
                    }
                }
            }
        }
        assert_eq!(missing.last(), Some(&0), "{missing:?}");
        assert!(missing.iter().sum::<usize>() < 8 * count, "{missing:?}");
        // What is only used once doesn't take much room.
        let mut recent: Recent<Pair, usize> = Recent::new();
        ids.iter().for_each(|&id| recent.insert(Pair(id, id), 0));
        assert!(recent.new.len() + recent.old.len() <= 2 * RECENT);
    }

    #[test]
    fn what_was_used_last_survives_a_restart() {
        let mut store = Store::new();
        let id = |n: usize, store: &mut Store| {
            store.add(&Term::literal((0..20).map(|i| n >> i & 1 == 1).collect()))
        };
        // It has been full four times then, so it has twice the room, and is empty but for
        // the old half. The next times are when that is full.
        let full = [4 * RECENT, 6 * RECENT, 8 * RECENT];
        let ids: Vec<_> = (0..=full[2] + 1).map(|n| id(n, &mut store)).collect();
        let mut recent: Recent<Pair, usize> = Recent::new();
        for (n, &id) in ids.iter().enumerate() {
            recent.insert(Pair(id, id), n);
            let count = n + 1;
            if full.iter().any(|full| count.abs_diff(*full) <= 1) {
                let mut after = recent.clone();
                after.restart();
                // At least as many as there is room for at first.
                for (last, &id) in ids[..count].iter().enumerate().skip(count - RECENT) {
                    let position = after.new.get(&Pair(id, id)).or(after.old.get(&Pair(id, id)));
                    assert_eq!(position, Some(last), "after {count}");
                }
            }
        }
    }
}
