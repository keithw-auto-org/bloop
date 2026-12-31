//! The checker's terms, hash-consed, and the purely syntactic operations on
//! them: parts, substitution, and matching.
//!
//! A table that lives for a whole check holds every distinct variable and
//! call once, and every distinct block of 64 leading bits. A term is up to
//! 63 leading bits, held in a word, and the index of what follows them. So
//! two terms are identical exactly when those are equal, identical subterms
//! are shared, and a short string takes no space in the table.
//!
//! A term can be exponentially larger as a tree than in the table, so every
//! operation here visits a shared call once.

use crate::hash::{HashSet, Index};
use crate::table::{Key, Table};
use crate::term::{Atom, Builder, Head, Step, Tail, Term};
use crate::words;
#[cfg(verus_only)]
use crate::language::{self, Bits, encode_term};
#[cfg(verus_only)]
use crate::proof::{self, with_bits};
#[cfg(verus_only)]
use crate::unambiguous as unique;
#[cfg(verus_only)]
use crate::rules::{
    Bindings, has_v0, hypothesis, matching, part, passes_v1, replace, subst, valid_body, valid_term,
};
#[cfg(verus_only)]
use crate::soundness::more_functions;
#[cfg(verus_only)]
use crate::words::{lowest, marked};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::arithmetic::power2::*;
#[cfg(verus_only)]
use vstd::std_specs::btree::btree_map_wf;
#[cfg(verus_only)]
use vstd::prelude::*;
use std::collections::BTreeMap;

verus! {

/// A term.
// Without this, each would have 4 unused bytes.
#[repr(Rust, packed(4))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[verifier::external_derive]
pub struct Id {
    /// Up to 63 leading bits: the first is the lowest bit of the word, and
    /// a 1 follows the last, so no bits is the word 1.
    bits: u64,
    /// The index of the entry for what follows them.
    entry: u32,
}

/// The shape of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::external_derive]
pub enum Node {
    /// The empty string.
    E,
    /// A bit followed by a term.
    Bit(bool, Id),
    /// The variable `vN`.
    Var(u32),
    /// The call `fN s t`.
    Call(u32, Id, Id),
}

/// What the table holds: a term with no leading bits, or a block.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::external_derive]
enum Shape {
    E,
    Var(u32),
    Call(u32, Id, Id),
    /// 64 bits, the first lowest, followed by the entry with this index.
    Block(u64, u32),
}

/// A shape, and facts about the term it is the root of.
#[derive(Clone, Copy)]
#[verifier::external_derive]
struct Entry {
    shape: Shape,
    /// The term has no variables.
    closed: bool,
    /// Every function in the term is numbered below this.
    fns: u64,
}

/// A part of a list of entries. One is enough for most entries, but a call takes two in a
/// row, with an argument in each.
///
/// The lowest two bits of `more` say what starts here: 0 is for `E`, 1 for `Var`, 2 for
/// `Block` and 3 for `Call`. The next one is 1 if it's closed. The others are `fns`, or for
/// a call, the lower bits of its function. The second slot of a call has a 0 for the first
/// two, so it looks like an `E`. Then come the other 3 bits of the function, and `fns`.
#[repr(Rust, packed(4))]
#[derive(Clone, Copy)]
#[verifier::external_derive]
struct Slot {
    bits: u64,
    entry: u32,
    more: u32,
}

/// From here on, `fns` isn't exact. No program has that many functions, but a term can still
/// say so.
const MANY: u64 = 0x7ff_ffff;

/// What is stored for some `fns`. It's never less.
spec fn stored(fns: u64) -> u64 {
    if fns < MANY { fns } else { u64::MAX }
}

spec fn unpacked(slots: Seq<Slot>, i: int) -> Entry {
    let slot = slots[i];
    let closed = slot.more / 4 % 2 == 1;
    if slot.more % 4 == 0 {
        Entry { shape: Shape::E, closed: true, fns: 0 }
    } else if slot.more % 4 == 1 {
        Entry { shape: Shape::Var(slot.entry), closed: false, fns: 0 }
    } else if slot.more % 4 == 2 {
        let shape = Shape::Block(slot.bits, slot.entry);
        Entry { shape, closed, fns: stored((slot.more / 8) as u64) }
    } else {
        let next = slots[i + 1];
        let f = (slot.more / 8 + 0x2000_0000 * (next.more / 4 % 8)) as u32;
        let (a, b) = (Id { bits: slot.bits, entry: slot.entry }, Id { bits: next.bits, entry: next.entry });
        Entry { shape: Shape::Call(f, a, b), closed, fns: stored((next.more / 32) as u64) }
    }
}

/// What is put into the two slots of a call can be taken out again.
proof fn split_and_joined(f: u32, closed: u32, fns: u32)
    requires closed == 0 || closed == 4, fns <= 0x7ff_ffff,
    ensures ({
        let first = 3 + closed + 8 * (f % 0x2000_0000);
        let second = 4 * (f / 0x2000_0000) + 32 * fns;
        &&& first <= u32::MAX && second <= u32::MAX
        &&& first % 4 == 3 && first / 4 % 2 == closed / 4 && first / 8 == f % 0x2000_0000
        &&& second % 4 == 0 && second / 4 % 8 == f / 0x2000_0000 && second / 32 == fns
        &&& f % 0x2000_0000 + 0x2000_0000 * (f / 0x2000_0000) == f
    }),
{
}

/// And that for a block.
proof fn block_and_back(closed: u32, fns: u32)
    requires closed == 0 || closed == 4, fns <= 0x7ff_ffff,
    ensures ({
        let more = 2 + closed + 8 * fns;
        more <= u32::MAX && more % 4 == 2 && more / 4 % 2 == closed / 4 && more / 8 == fns
    }),
{
}

/// A list of entries that takes little memory. Its second slots count as entries as well.
#[derive(Clone, Default)]
#[verifier::external_derive]
struct Entries(Vec<Slot>);

impl Entries {
    /// Whether every call has its second slot.
    spec fn is_whole(self) -> bool {
        forall|i: int| 0 <= i < self.0@.len() && (#[trigger] self.0@[i]).more % 4 == 3
            ==> i + 1 < self.0@.len()
    }

    spec fn view(self) -> Seq<Entry> {
        Seq::new(self.0@.len(), |i: int| unpacked(self.0@, i))
    }

    fn new() -> (list: Entries)
        ensures list@ == Seq::<Entry>::empty(), list.is_whole(),
    {
        let list = Entries(Vec::new());
        proof { assert(list@ =~= Seq::<Entry>::empty()); }
        list
    }

    fn len(&self) -> (count: usize)
        ensures count == self@.len(),
    {
        self.0.len()
    }

    #[inline(always)]
    fn shape(&self, i: usize) -> (shape: Shape)
        requires self.is_whole(), i < self@.len(),
        ensures shape == self@[i as int].shape,
    {
        let slot = self.0[i];
        match slot.more % 4 {
            0 => Shape::E,
            1 => Shape::Var(slot.entry),
            2 => Shape::Block(slot.bits, slot.entry),
            _ => {
                let _count = self.0.len();
                proof { assert(self.0@[i as int].more % 4 == 3 && i + 1 < _count); }
                let next = self.0[i + 1];
                let f = slot.more / 8 + 0x2000_0000 * (next.more / 4 % 8);
                let a = Id { bits: slot.bits, entry: slot.entry };
                Shape::Call(f, a, Id { bits: next.bits, entry: next.entry })
            }
        }
    }

    #[inline(always)]
    fn closed(&self, i: usize) -> (closed: bool)
        requires i < self@.len(),
        ensures closed == self@[i as int].closed,
    {
        let more = self.0[i].more;
        match more % 4 {
            0 => true,
            1 => false,
            _ => more / 4 % 2 == 1,
        }
    }

    #[inline(always)]
    fn fns(&self, i: usize) -> (fns: u64)
        requires self.is_whole(), i < self@.len(),
        ensures fns == self@[i as int].fns, stored(fns) == fns,
    {
        let more = self.0[i].more;
        let fns = match more % 4 {
            0 | 1 => 0,
            2 => more / 8,
            _ => {
                let _count = self.0.len();
                proof { assert(self.0@[i as int].more % 4 == 3 && i + 1 < _count); }
                self.0[i + 1].more / 32
            }
        };
        if (fns as u64) < MANY { fns as u64 } else { u64::MAX }
    }

    /// Adds an entry, and maybe an `E` after it.
    #[inline(always)]
    fn push(&mut self, entry: Entry)
        requires
            old(self).is_whole(),
            entry.shape is E ==> entry.closed && entry.fns == 0,
            entry.shape is Var ==> !entry.closed && entry.fns == 0,
        ensures
            final(self).is_whole(),
            final(self)@.len() > old(self)@.len(),
            final(self)@.take(old(self)@.len() as int) == old(self)@,
            final(self)@[old(self)@.len() as int]
                == (Entry { shape: entry.shape, closed: entry.closed, fns: stored(entry.fns) }),
            forall|i: int| old(self)@.len() < i < final(self)@.len() ==> #[trigger] final(self)@[i]
                == (Entry { shape: Shape::E, closed: true, fns: 0 }),
    {
        let ghost before = *self;
        let fns = if entry.fns < MANY { entry.fns as u32 } else { MANY as u32 };
        let closed = if entry.closed { 4u32 } else { 0u32 };
        match entry.shape {
            Shape::E => self.0.push(Slot { bits: 0, entry: 0, more: 0 }),
            Shape::Var(x) => self.0.push(Slot { bits: 0, entry: x, more: 1 }),
            Shape::Block(bits, rest) => {
                proof { block_and_back(closed, fns); }
                self.0.push(Slot { bits, entry: rest, more: 2 + closed + 8 * fns });
            }
            Shape::Call(f, a, b) => {
                proof { split_and_joined(f, closed, fns); }
                let more = 3 + closed + 8 * (f % 0x2000_0000);
                self.0.push(Slot { bits: a.bits, entry: a.entry, more });
                let more = 4 * (f / 0x2000_0000) + 32 * fns;
                self.0.push(Slot { bits: b.bits, entry: b.entry, more });
            }
        }
        proof {
            let n = before@.len() as int;
            assert(self.0@.take(n) =~= before.0@);
            assert forall|i: int| 0 <= i < n implies #[trigger] self@[i] == before@[i] by {
                assert(self.0@[i] == before.0@[i]);
                if before.0@[i].more % 4 == 3 { assert(self.0@[i + 1] == before.0@[i + 1]); }
            }
            assert(self@.take(n) =~= before@);
        }
    }
}

/// Finds an entry by its shape. What it says is always checked, so nothing here
/// has to be right.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
struct Finder(Index);

#[derive(Clone, Default)]
#[verifier::external_derive]
pub struct Store {
    entries: Entries,
    finder: Finder,
}

impl Finder {
    /// Where the entry for `shape` may be. If this is `None`, it expects one to be
    /// added at the end.
    #[verifier::external_body]
    fn find_or_add(&mut self, shape: &Shape, entries: &Entries) -> Option<u32> {
        let is_it = |i: u32| entries.shape(i as usize) == *shape;
        self.0.find_or_add_with(shape, entries.len(), is_it)
    }
}

#[verifier::external_body]
fn too_many_terms() -> ! {
    panic!("a proof needs fewer than 2^32 terms at once")
}

/// The term that an entry is the root of.
spec fn entry_term(entries: Seq<Entry>, i: nat) -> language::Term
    decreases i,
{
    if i >= entries.len() {
        language::Term::E
    } else {
        match entries[i as int].shape {
            Shape::E => language::Term::E,
            Shape::Var(x) => language::Term::Var(x),
            Shape::Block(bits, rest) => if rest < i {
                with_bits(lowest(bits as nat, 64), entry_term(entries, rest as nat))
            } else {
                language::Term::E
            },
            Shape::Call(f, a, b) => if a.entry < i && b.entry < i {
                language::Term::Call(
                    f,
                    Box::new(with_bits(marked(a.bits as nat), entry_term(entries, a.entry as nat))),
                    Box::new(with_bits(marked(b.bits as nat), entry_term(entries, b.entry as nat))),
                )
            } else {
                language::Term::E
            },
        }
    }
}

/// Whether a term has no variables.
pub open spec fn no_variables(t: language::Term) -> bool
    decreases t,
{
    match t {
        language::Term::E => true,
        language::Term::Var(_) => false,
        language::Term::Bit(_, rest) => no_variables(*rest),
        language::Term::Call(_, a, b) => no_variables(*a) && no_variables(*b),
    }
}

/// Whether the parts of a shape are among the first `count` entries.
spec fn shape_ok(shape: Shape, count: nat) -> bool {
    match shape {
        Shape::E | Shape::Var(_) => true,
        Shape::Block(_, rest) => rest < count,
        Shape::Call(_, a, b) => a.entry < count && b.entry < count && a.bits > 0 && b.bits > 0,
    }
}

/// Whether what an entry says about its term is right.
spec fn entry_ok(entries: Seq<Entry>, i: int) -> bool {
    let t = entry_term(entries, i as nat);
    &&& shape_ok(entries[i].shape, i as nat)
    &&& entries[i].closed == no_variables(t)
    &&& valid_term(t, entries[i].fns as nat)
}

proof fn bits_facts(bits: Bits, end: language::Term, count: nat)
    ensures
        no_variables(with_bits(bits, end)) == no_variables(end),
        valid_term(with_bits(bits, end), count) == valid_term(end, count),
    decreases bits.len(),
{
    if bits.len() > 0 { bits_facts(bits.drop_first(), end, count); }
}

/// Bits in front of bits.
pub proof fn bits_twice(a: Bits, b: Bits, end: language::Term)
    ensures with_bits(a + b, end) == with_bits(a, with_bits(b, end)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        bits_twice(a.drop_first(), b, end);
    }
}

/// More entries don't change what the ones before are.
proof fn same_entry(entries: Seq<Entry>, more: Seq<Entry>, i: nat)
    requires i < entries.len(), entries.len() <= more.len(), more.take(entries.len() as int) == entries,
    ensures entry_term(more, i) == entry_term(entries, i),
    decreases i,
{
    assert(more.take(entries.len() as int)[i as int] == more[i as int]);
    match entries[i as int].shape {
        Shape::Block(_, rest) => if rest < i { same_entry(entries, more, rest as nat); },
        Shape::Call(_, a, b) => if a.entry < i && b.entry < i {
            same_entry(entries, more, a.entry as nat);
            same_entry(entries, more, b.entry as nat);
        },
        _ => {}
    }
}

impl Id {
    pub closed spec fn word(self) -> nat {
        self.bits as nat
    }
}

impl Store {
    /// Every entry's parts come before it, and what it says about them is right.
    pub closed spec fn ok(self) -> bool {
        &&& self.entries.is_whole()
        &&& forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] entry_ok(self.entries@, i)
    }

    /// Whether an id stands for a term.
    pub closed spec fn has(self, t: Id) -> bool {
        t.bits > 0 && t.entry < self.entries@.len()
    }

    /// The term that an id stands for.
    pub closed spec fn at(self, t: Id) -> language::Term {
        with_bits(marked(t.bits as nat), entry_term(self.entries@, t.entry as nat))
    }

    /// Whether this has all that a store had before, and ids mean the same.
    pub closed spec fn grew(self, before: Store) -> bool {
        &&& before.entries@.len() <= self.entries@.len()
        &&& self.entries@.take(before.entries@.len() as int) == before.entries@
    }

    pub proof fn still(self, before: Store, t: Id)
        requires self.grew(before), before.has(t),
        ensures self.has(t), self.at(t) == before.at(t),
    {
        same_entry(before.entries@, self.entries@, t.entry as nat);
    }

    pub proof fn grew_twice(self, middle: Store, before: Store)
        requires self.grew(middle), middle.grew(before),
        ensures self.grew(before),
    {
        assert(self.entries@.take(before.entries@.len() as int)
            =~= middle.entries@.take(before.entries@.len() as int));
    }

    /// The index of an entry for `shape`, adding one if there isn't.
    fn intern(&mut self, shape: Shape) -> (i: u32)
        requires old(self).ok(), shape_ok(shape, old(self).entries@.len()),
        ensures
            final(self).ok(),
            final(self).grew(*old(self)),
            i < final(self).entries@.len(),
            final(self).entries@[i as int].shape == shape,
    {
        proof { assert(self.entries@.take(self.entries@.len() as int) =~= self.entries@); }
        if let Some(i) = self.finder.find_or_add(&shape, &self.entries) {
            if (i as usize) < self.entries.len() && same_shape(&self.entries.shape(i as usize), &shape) {
                return i;
            }
        }
        let i = self.entries.len();
        // There may be two more.
        if i >= u32::MAX as usize - 1 {
            too_many_terms();
        }
        let ghost before = self.entries@;
        let (closed, fns) = match shape {
            Shape::E => (true, 0),
            Shape::Var(_) => (false, 0),
            Shape::Block(_, rest) => {
                let rest = rest as usize;
                (self.entries.closed(rest), self.entries.fns(rest))
            }
            Shape::Call(f, a, b) => {
                let (a, b) = (a.entry as usize, b.entry as usize);
                let fns = max(self.entries.fns(a), self.entries.fns(b));
                (self.entries.closed(a) && self.entries.closed(b), max(f as u64 + 1, fns))
            }
        };
        self.entries.push(Entry { shape, closed, fns });
        proof {
            let now = self.entries@;
            assert(now.take(before.len() as int) =~= before);
            assert forall|k: int| 0 <= k < now.len() implies #[trigger] entry_ok(now, k) by {
                if k < before.len() {
                    assert(entry_ok(before, k));
                    same_entry(before, now, k as nat);
                } else if k == before.len() {
                    self.new_entry_ok(before);
                }
            }
        }
        i as u32
    }

    proof fn new_entry_ok(self, before: Seq<Entry>)
        requires
            self.entries@.len() > before.len(),
            self.entries@.take(before.len() as int) == before,
            forall|k: int| 0 <= k < before.len() ==> #[trigger] entry_ok(before, k),
            ({
                let e = self.entries@[before.len() as int];
                shape_ok(e.shape, before.len()) && match e.shape {
                    Shape::E => e.closed && e.fns == 0,
                    Shape::Var(_) => !e.closed && e.fns == 0,
                    Shape::Block(_, rest) => e.closed == before[rest as int].closed
                        && e.fns == before[rest as int].fns,
                    Shape::Call(f, a, b) => {
                        let (a, b) = (before[a.entry as int], before[b.entry as int]);
                        &&& e.closed == (a.closed && b.closed)
                        &&& e.fns > f && e.fns >= a.fns && e.fns >= b.fns
                    }
                }
            }),
        ensures entry_ok(self.entries@, before.len() as int),
    {
        let now = self.entries@;
        let e = now[before.len() as int];
        match e.shape {
            Shape::Block(bits, rest) => {
                assert(entry_ok(before, rest as int));
                same_entry(before, now, rest as nat);
                bits_facts(lowest(bits as nat, 64), entry_term(now, rest as nat), e.fns as nat);
            }
            Shape::Call(f, a, b) => {
                for_each_part(before, now, a, e.fns as nat);
                for_each_part(before, now, b, e.fns as nat);
            }
            _ => {}
        }
    }

    /// The term for `shape`, with no bits in front of it.
    fn whole(&mut self, shape: Shape) -> (t: Id)
        requires old(self).ok(), shape_ok(shape, old(self).entries@.len()),
        ensures
            final(self).ok(),
            final(self).grew(*old(self)),
            final(self).has(t),
            t.bits == 1,
            final(self).entries@[t.entry as int].shape == shape,
            final(self).at(t) == entry_term(final(self).entries@, t.entry as nat),
    {
        Id { bits: 1, entry: self.intern(shape) }
    }

    pub fn e(&mut self) -> (t: Id)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(t),
            final(self).at(t) == language::Term::E,
    {
        self.whole(Shape::E)
    }

    pub fn var(&mut self, x: u32) -> (t: Id)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(t),
            final(self).at(t) == language::Term::Var(x), t.word() == 1,
    {
        self.whole(Shape::Var(x))
    }

    pub fn call(&mut self, f: u32, a: Id, b: Id) -> (t: Id)
        requires old(self).ok(), old(self).has(a), old(self).has(b),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(t),
            final(self).at(t)
                == language::Term::Call(f, Box::new(old(self).at(a)), Box::new(old(self).at(b))),
    {
        let t = self.whole(Shape::Call(f, a, b));
        proof {
            assert(entry_ok(self.entries@, t.entry as int));
            self.still(*old(self), a);
            self.still(*old(self), b);
        }
        t
    }

    /// A term whose leading bits are those of `s` and then those of `t`, if they fit in
    /// one id.
    pub fn both_leading(&self, s: Id, t: Id) -> (r: Option<Id>)
        requires self.ok(), self.has(s), self.has(t),
        ensures r matches Some(u) ==> self.has(u) && crate::unfolding::leading_bits(self.at(u))
            == crate::unfolding::leading_bits(self.at(s)) + crate::unfolding::leading_bits(self.at(t)),
    {
        let is_short = |t: Id| -> (short: bool)
            requires t.entry < self.entries@.len(),
            ensures short ==> !(self.entries@[t.entry as int].shape is Block),
        {
            match self.entries.shape(t.entry as usize) {
                Shape::Block(..) => false,
                _ => true,
            }
        };
        if !is_short(s) || !is_short(t) {
            return None;
        }
        let n = words::count(s.bits);
        proof {
            lemma_pow2_strictly_increases(n as nat, 64);
            lemma2_to64_rest();
            vstd::bits::lemma_u64_shl_is_mul(1, n as u64);
            lemma_pow2_unfold(n as nat + 1);
            words::marked_front((s.bits - pow2(n as nat)) as nat, n as nat, 1);
            assert(1 * pow2(n as nat) == pow2(n as nat));
            assert(marked(1) =~= seq![]);
            assert(marked(s.bits as nat) =~= lowest((s.bits - pow2(n as nat)) as nat, n as nat));
        }
        let front = s.bits - (1u64 << n);
        let (bits, block) = words::join(front, n, t.bits);
        if block.is_some() {
            return None;
        }
        proof {
            let (x, y) = (entry_term(self.entries@, s.entry as nat), entry_term(self.entries@, t.entry as nat));
            assert(!(x is Bit) && !(y is Bit));
            crate::unfolding::leading_bits_are(marked(s.bits as nat), x);
            crate::unfolding::leading_bits_are(marked(t.bits as nat), y);
            crate::unfolding::leading_bits_are(marked(bits as nat), x);
            assert(marked(bits as nat) =~= marked(s.bits as nat) + marked(t.bits as nat));
        }
        Some(Id { bits, entry: s.entry })
    }

    /// The lowest `n` bits of a word, the first lowest, followed by `t`. The
    /// others have to be 0.
    fn word(&mut self, word: u64, n: u32, t: Id) -> (r: Id)
        requires old(self).ok(), old(self).has(t), n <= 64, word < pow2(n as nat),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == with_bits(lowest(word as nat, n as nat), old(self).at(t)),
    {
        let (bits, block) = words::join(word, n, t.bits);
        let ghost end = entry_term(self.entries@, t.entry as nat);
        proof {
            assert(self.entries@.take(self.entries@.len() as int) =~= self.entries@);
            bits_twice(lowest(word as nat, n as nat), marked(t.bits as nat), end);
        }
        match block {
            None => {
                proof { assert(words::both(bits, None) =~= marked(bits as nat)); }
                Id { bits, entry: t.entry }
            }
            Some(block) => {
                let entry = self.intern(Shape::Block(block, t.entry));
                proof {
                    assert(entry_ok(self.entries@, entry as int));
                    same_entry(old(self).entries@, self.entries@, t.entry as nat);
                    bits_twice(marked(bits as nat), lowest(block as nat, 64), end);
                }
                Id { bits, entry }
            }
        }
    }

    /// `b`, followed by `t`.
    pub fn bit(&mut self, b: bool, t: Id) -> (r: Id)
        requires old(self).ok(), old(self).has(t),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == language::Term::Bit(b, Box::new(old(self).at(t))),
    {
        proof {
            lemma2_to64();
            let one = lowest(b as nat, 1);
            reveal_with_fuel(lowest, 2);
            assert(one =~= seq![b]);
            assert(one.drop_first() =~= seq![]);
            reveal_with_fuel(with_bits, 2);
        }
        self.word(b as u64, 1, t)
    }

    /// `bits`, first to last, followed by `t`.
    pub fn bits(&mut self, bits: &[bool], t: Id) -> (r: Id)
        requires old(self).ok(), old(self).has(t),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == with_bits(bits@, old(self).at(t)),
    {
        // Up to 64 at a time, from the last.
        let (mut r, mut left) = (t, bits.len());
        let ghost end = self.at(t);
        proof {
            assert(self.entries@.take(self.entries@.len() as int) =~= self.entries@);
            assert(bits@.skip(left as int) =~= seq![]);
        }
        while left > 0
            invariant
                left <= bits@.len(), bits@.len() <= usize::MAX,
                self.ok(), self.grew(*old(self)), self.has(r),
                self.at(r) == with_bits(bits@.skip(left as int), end),
            decreases left,
        {
            let n = if left < 64 { left } else { 64 };
            left -= n;
            let word = words::from_bits(bits, left, n as u32);
            let ghost before = *self;
            r = self.word(word, n as u32, r);
            proof {
                self.grew_twice(before, *old(self));
                let some = bits@.subrange(left as int, left + n);
                bits_twice(some, bits@.skip(left + n), end);
                assert(bits@.skip(left as int) =~= some + bits@.skip(left + n));
            }
        }
        proof { assert(bits@.skip(0) =~= bits@); }
        r
    }

    pub fn node(&self, t: Id) -> (node: Node)
        requires self.ok(), self.has(t),
        ensures match node {
            Node::E => self.at(t) == language::Term::E,
            Node::Var(x) => self.at(t) == language::Term::Var(x),
            Node::Bit(b, rest) => self.has(rest)
                && self.at(t) == language::Term::Bit(b, Box::new(self.at(rest))),
            Node::Call(f, a, b) => self.has(a) && self.has(b)
                && self.at(t) == language::Term::Call(f, Box::new(self.at(a)), Box::new(self.at(b))),
        },
    {
        if t.bits != 1 {
            let rest = Id { bits: t.bits / 2, entry: t.entry };
            proof {
                let bits = marked(t.bits as nat);
                assert(bits.drop_first() =~= marked(t.bits as nat / 2));
            }
            return Node::Bit(t.bits % 2 == 1, rest);
        }
        proof { assert(entry_ok(self.entries@, t.entry as int)); }
        match self.entries.shape(t.entry as usize) {
            Shape::E => Node::E,
            Shape::Var(x) => Node::Var(x),
            Shape::Call(f, a, b) => Node::Call(f, a, b),
            Shape::Block(block, entry) => {
                let (b, bits) = words::first_of_block(block);
                proof {
                    let all = lowest(block as nat, 64);
                    assert(all.drop_first() =~= marked(bits as nat));
                }
                Node::Bit(b, Id { bits, entry })
            }
        }
    }

    /// Whether `t` has no variables.
    pub fn is_closed(&self, t: Id) -> (closed: bool)
        requires self.ok(), self.has(t),
        ensures closed == no_variables(self.at(t)),
    {
        proof {
            assert(entry_ok(self.entries@, t.entry as int));
            bits_facts(marked(t.bits as nat), entry_term(self.entries@, t.entry as nat), 0);
        }
        self.entries.closed(t.entry as usize)
    }

    /// Every function in `t` is numbered below this.
    pub fn fns(&self, t: Id) -> (count: u64)
        requires self.ok(), self.has(t),
        ensures valid_term(self.at(t), count as nat),
    {
        let count = self.entries.fns(t.entry as usize);
        proof {
            assert(entry_ok(self.entries@, t.entry as int));
            bits_facts(marked(t.bits as nat), entry_term(self.entries@, t.entry as nat), count as nat);
        }
        count
    }

    /// Whether `t` has no variables or calls: just bits, then `e`.
    pub fn is_literal(&self, t: Id) -> (literal: bool)
        requires self.ok(), self.has(t),
        ensures literal ==> no_variables(self.at(t)) && valid_term(self.at(t), 0),
    {
        self.is_closed(t) && self.fns(t) == 0
    }

    /// Whether `t` starts at one of some places in a long string, about every 1000 bits. For
    /// all strings that end like this one, they are the same places.
    pub fn is_milestone(&self, t: Id) -> bool
        requires self.ok(), self.has(t),
    {
        // With less than 8 bits left of a piece. The most that is taken at once is 8, so this
        // doesn't miss any.
        t.bits < 256 && t.entry % 16 == 0 && self.is_long(t)
    }

    /// Whether `t` starts with more bits than are kept in an id.
    pub fn is_long(&self, t: Id) -> bool
        requires self.ok(), self.has(t),
    {
        match self.entries.shape(t.entry as usize) {
            Shape::Block(..) => true,
            _ => false,
        }
    }

    /// `t` without its leading bits.
    pub fn skip_bits(&self, t: Id) -> (head: Id)
        requires self.ok(), self.has(t),
        ensures self.is_head(t, head),
    {
        let mut entry = t.entry;
        let ghost mut bits = marked(t.bits as nat);
        loop
            invariant
                self.ok(),
                entry < self.entries@.len(),
                self.at(t) == with_bits(bits, entry_term(self.entries@, entry as nat)),
            decreases entry,
        {
            proof { assert(entry_ok(self.entries@, entry as int)); }
            match self.entries.shape(entry as usize) {
                Shape::Block(_block, rest) => {
                    proof {
                        let more = lowest(_block as nat, 64);
                        bits_twice(bits, more, entry_term(self.entries@, rest as nat));
                        bits = bits + more;
                    }
                    entry = rest;
                }
                _ => {
                    let head = Id { bits: 1, entry };
                    proof {
                        assert(self.at(head) == entry_term(self.entries@, entry as nat));
                        assert(self.at(t) == with_bits(bits, self.at(head)));
                    }
                    return head;
                }
            }
        }
    }

    /// Whether `head` is what follows t's leading bits.
    pub open spec fn is_head(self, t: Id, head: Id) -> bool {
        &&& self.has(head)
        &&& !(self.at(head) is Bit)
        &&& exists|bits: Bits| self.at(t) == #[trigger] with_bits(bits, self.at(head))
    }

    /// Splits `t` into its leading bits and what follows them.
    pub fn split_bits(&self, t: Id) -> (r: (Vec<bool>, Id))
        requires self.ok(), self.has(t),
        ensures
            self.has(r.1), !(self.at(r.1) is Bit),
            self.at(t) == with_bits(r.0@, self.at(r.1)),
    {
        let mut bits = Vec::new();
        let n = words::count(t.bits);
        words::push_bits(&mut bits, t.bits, n);
        proof {
            words::marked_is_lowest(t.bits as nat, n as nat);
            assert(bits@ =~= marked(t.bits as nat));
        }
        let mut entry = t.entry;
        loop
            invariant
                self.ok(),
                entry < self.entries@.len(),
                self.at(t) == with_bits(bits@, entry_term(self.entries@, entry as nat)),
            decreases entry,
        {
            proof { assert(entry_ok(self.entries@, entry as int)); }
            match self.entries.shape(entry as usize) {
                Shape::Block(block, rest) => {
                    proof {
                        let end = entry_term(self.entries@, rest as nat);
                        bits_twice(bits@, lowest(block as nat, 64), end);
                    }
                    words::push_bits(&mut bits, block, 64);
                    entry = rest;
                }
                _ => {
                    let head = Id { bits: 1, entry };
                    proof { assert(self.at(head) == entry_term(self.entries@, entry as nat)); }
                    return (bits, head);
                }
            }
        }
    }
}

/// A term with one hole. Save only what is needed to fill it, outermost first.
pub struct Context(Vec<Parent>);

enum Parent {
    /// This many leading bits, in a word, the first lowest.
    Bits(u64, u32),
    First(u32, Id),  // fN _ b
    Second(u32, Id), // fN a _
}

spec fn parent_ok(store: Store, parent: Parent) -> bool {
    match parent {
        Parent::Bits(word, n) => n <= 64 && word < pow2(n as nat),
        Parent::First(_, t) | Parent::Second(_, t) => store.has(t),
    }
}

/// A parent with t in its hole.
spec fn parent_of(store: Store, parent: Parent, t: language::Term) -> language::Term {
    match parent {
        Parent::Bits(word, n) => with_bits(lowest(word as nat, n as nat), t),
        Parent::First(f, b) => language::Term::Call(f, Box::new(t), Box::new(store.at(b))),
        Parent::Second(f, a) => language::Term::Call(f, Box::new(store.at(a)), Box::new(t)),
    }
}

/// All of them, from the outermost, with t in the last one's hole.
spec fn filled(store: Store, parents: Seq<Parent>, t: language::Term) -> language::Term
    decreases parents.len(),
{
    if parents.len() == 0 {
        t
    } else {
        filled(store, parents.drop_last(), parent_of(store, parents.last(), t))
    }
}

/// The same in a store that has grown.
proof fn still_filled(store: Store, more: Store, parents: Seq<Parent>, t: language::Term)
    requires
        more.grew(store),
        forall|i: int| 0 <= i < parents.len() ==> parent_ok(store, #[trigger] parents[i]),
    ensures
        filled(more, parents, t) == filled(store, parents, t),
        forall|i: int| 0 <= i < parents.len() ==> parent_ok(more, #[trigger] parents[i]),
    decreases parents.len(),
{
    if parents.len() > 0 {
        let (rest, last) = (parents.drop_last(), parents.last());
        assert forall|i: int| 0 <= i < rest.len() implies parent_ok(store, #[trigger] rest[i]) by {
            assert(rest[i] == parents[i]);
        }
        match last {
            Parent::First(_, t) | Parent::Second(_, t) => more.still(store, t),
            _ => {}
        }
        still_filled(store, more, rest, parent_of(store, last, t));
        assert forall|i: int| 0 <= i < parents.len() implies parent_ok(more, #[trigger] parents[i]) by {
            if i < rest.len() { assert(parents[i] == rest[i]); }
        }
    }
}

impl Context {
    /// It means the same in a store that has grown.
    pub proof fn still(self, store: Store, more: Store)
        requires self.ok(store), more.grew(store),
        ensures
            self.ok(more),
            forall|t: language::Term| #[trigger] self.around(more, t) == self.around(store, t),
    {
        assert forall|t: language::Term| #[trigger] self.around(more, t) == self.around(store, t) by {
            still_filled(store, more, self.0@, t);
        }
        still_filled(store, more, self.0@, language::Term::E);
    }

    pub closed spec fn ok(self, store: Store) -> bool {
        forall|i: int| 0 <= i < self.0@.len() ==> parent_ok(store, #[trigger] self.0@[i])
    }

    /// The whole term, with t in the hole.
    pub closed spec fn around(self, store: Store, t: language::Term) -> language::Term {
        filled(store, self.0@, t)
    }

    pub fn fill(self, store: &mut Store, part: Id) -> (r: Id)
        requires old(store).ok(), old(store).has(part), self.ok(*old(store)),
        ensures
            final(store).ok(), final(store).grew(*old(store)), final(store).has(r),
            final(store).at(r) == self.around(*old(store), old(store).at(part)),
    {
        let mut parents = self.0;
        let mut t = part;
        proof { store.grew_nothing(); }
        while parents.len() > 0
            invariant
                store.ok(), store.grew(*old(store)), store.has(t),
                forall|i: int| 0 <= i < parents@.len() ==> parent_ok(*store, #[trigger] parents@[i]),
                filled(*store, parents@, store.at(t))
                    == filled(*old(store), self.0@, old(store).at(part)),
            decreases parents.len(),
        {
            let ghost (before, all) = (*store, parents@);
            let parent = parents.pop().unwrap();
            proof { assert(parent == all.last() && parents@ == all.drop_last()); }
            t = match parent {
                Parent::Bits(word, n) => store.word(word, n, t),
                Parent::First(f, b) => store.call(f, t, b),
                Parent::Second(f, a) => store.call(f, a, t),
            };
            proof {
                store.grew_twice(before, *old(store));
                assert forall|i: int| 0 <= i < parents@.len()
                    implies parent_ok(before, #[trigger] parents@[i]) by {
                    assert(parents@[i] == all[i]);
                }
                still_filled(before, *store, parents@, store.at(t));
            }
        }
        t
    }
}

/// More steps past bits.
proof fn past_bits(bits: Bits, t: language::Term, path: Seq<language::Step>)
    requires path.len() >= bits.len(), forall|i: int| 0 <= i < bits.len() ==> path[i] is S,
    ensures
        part(with_bits(bits, t), path) == part(t, path.skip(bits.len() as int)),
        forall|new: language::Term| replace(with_bits(bits, t), path, new)
            == with_bits(bits, #[trigger] replace(t, path.skip(bits.len() as int), new)),
    decreases bits.len(),
{
    if bits.len() == 0 {
        assert(path.skip(0) =~= path);
    } else {
        past_bits(bits.drop_first(), t, path.drop_first());
        assert(path.drop_first().skip(bits.len() - 1) =~= path.skip(bits.len() as int));
    }
}

/// There is no going past more bits than there are.
proof fn too_few_bits(t: language::Term, path: Seq<language::Step>, n: nat)
    requires
        n <= path.len(),
        forall|i: int| 0 <= i < n ==> path[i] is S,
        exists|bits: Bits, end: language::Term|
            t == #[trigger] with_bits(bits, end) && !(end is Bit) && bits.len() < n,
    ensures part(t, path) is None,
    decreases n,
{
    let (bits, end) = choose|bits: Bits, end: language::Term|
        t == #[trigger] with_bits(bits, end) && !(end is Bit) && bits.len() < n;
    if bits.len() > 0 {
        assert(with_bits(bits.drop_first(), end) == with_bits(bits.drop_first(), end));
        too_few_bits(with_bits(bits.drop_first(), end), path.drop_first(), (n - 1) as nat);
    }
}

impl Store {
    pub proof fn grew_nothing(self)
        ensures self.grew(self),
    {
        assert(self.entries@.take(self.entries@.len() as int) =~= self.entries@);
    }

    /// The leading bits of `t`, and then `end`.
    pub fn copy_bits(&mut self, t: Id, end: Id) -> (r: Id)
        requires old(self).ok(), old(self).has(t), old(self).has(end),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            exists|bits: Bits, head: language::Term| !(head is Bit)
                && old(self).at(t) == #[trigger] with_bits(bits, head)
                && final(self).at(r) == with_bits(bits, old(self).at(end)),
    {
        let mut blocks: Vec<u64> = Vec::new();
        let mut entry = t.entry;
        let ghost own = marked(t.bits as nat);
        let ghost entries = self.entries@;
        proof { assert(own + all_blocks(blocks@) =~= own); }
        loop
            invariant
                self.ok(), *self == *old(self), entries == self.entries@,
                entry < self.entries@.len(),
                own == marked(t.bits as nat),
                self.at(t) == with_bits(own + all_blocks(blocks@), entry_term(entries, entry as nat)),
            ensures !(entry_term(entries, entry as nat) is Bit),
            decreases entry,
        {
            proof { assert(entry_ok(self.entries@, entry as int)); }
            match self.entries.shape(entry as usize) {
                Shape::Block(block, rest) => {
                    proof {
                        let (now, more) = (own + all_blocks(blocks@), lowest(block as nat, 64));
                        bits_twice(now, more, entry_term(entries, rest as nat));
                        assert(blocks@.push(block).drop_last() =~= blocks@);
                        assert(now + more =~= own + all_blocks(blocks@.push(block)));
                    }
                    blocks.push(block);
                    entry = rest;
                }
                _ => break,
            }
        }
        let ghost (head, last) = (entry_term(entries, entry as nat), self.at(end));
        let ghost bits = own + all_blocks(blocks@);
        let ghost mut done: Bits = seq![];
        let mut r = end;
        proof {
            self.grew_nothing();
            assert(all_blocks(blocks@) + done =~= all_blocks(blocks@));
        }
        while blocks.len() > 0
            invariant
                self.ok(), self.grew(*old(self)), self.has(r),
                self.at(r) == with_bits(done, last),
                bits == own + (all_blocks(blocks@) + done),
            decreases blocks.len(),
        {
            let ghost (before, all) = (*self, blocks@);
            let block = blocks.pop().unwrap();
            proof { lemma2_to64_rest(); }
            r = self.word(block, 64, r);
            proof {
                self.grew_twice(before, *old(self));
                let more = lowest(block as nat, 64);
                bits_twice(more, done, last);
                assert(all_blocks(all) + done =~= all_blocks(blocks@) + (more + done));
                done = more + done;
            }
        }
        let n = words::count(t.bits);
        proof {
            lemma_pow2_strictly_increases(n as nat, 64);
            lemma2_to64_rest();
            vstd::bits::lemma_u64_shl_is_mul(1, n as u64);
            lemma_pow2_unfold(n as nat + 1);
            words::marked_front((t.bits - pow2(n as nat)) as nat, n as nat, 1);
            assert(1 * pow2(n as nat) == pow2(n as nat));
            assert(marked(1) =~= seq![]);
            assert(own =~= lowest((t.bits - pow2(n as nat)) as nat, n as nat));
        }
        let ghost before = *self;
        let r = self.word(t.bits - (1u64 << n), n, r);
        proof {
            self.grew_twice(before, *old(self));
            assert(all_blocks(blocks@) + done =~= done);
            bits_twice(own, done, last);
            assert(old(self).at(t) == with_bits(bits, head));
            assert(self.at(r) == with_bits(bits, last));
        }
        r
    }

    /// Takes the first `n` leading bits off `t`, if it has that many, for n up
    /// to 63: gives them in a word, the first lowest, and the rest.
    fn take_bits(&self, t: Id, n: u32) -> (r: Option<(u64, Id)>)
        requires self.ok(), self.has(t), n <= 63,
        ensures match r {
            Some((word, rest)) => word < pow2(n as nat) && self.has(rest)
                && self.at(t) == with_bits(lowest(word as nat, n as nat), self.at(rest)),
            None => exists|bits: Bits, end: language::Term|
                self.at(t) == #[trigger] with_bits(bits, end) && !(end is Bit) && bits.len() < n,
        },
    {
        proof { assert(entry_ok(self.entries@, t.entry as int)); }
        let ghost own = marked(t.bits as nat);
        let ghost end = entry_term(self.entries@, t.entry as nat);
        match self.entries.shape(t.entry as usize) {
            Shape::Block(block, entry) => {
                let ghost after = entry_term(self.entries@, entry as nat);
                proof {
                    bits_twice(own, lowest(block as nat, 64), after);
                    words::lowest_len(block as nat, 64);
                }
                let (word, bits) = words::take(t.bits, Some(block), n)?;
                if n <= words::count(t.bits) {
                    let rest = Id { bits, entry: t.entry };
                    proof {
                        let some = lowest(word as nat, n as nat);
                        bits_twice(some, words::both(bits, Some(block)), after);
                        bits_twice(marked(bits as nat), lowest(block as nat, 64), after);
                    }
                    Some((word, rest))
                } else {
                    let rest = Id { bits, entry };
                    proof { bits_twice(lowest(word as nat, n as nat), marked(bits as nat), after); }
                    Some((word, rest))
                }
            }
            _ => {
                proof { assert(words::both(t.bits, None) =~= own); }
                let (word, bits) = words::take(t.bits, None, n)?;
                let rest = Id { bits, entry: t.entry };
                proof {
                    assert(words::both(bits, None) =~= marked(bits as nat));
                    bits_twice(lowest(word as nat, n as nat), marked(bits as nat), end);
                }
                Some((word, rest))
            }
        }
    }
}

impl Store {
    /// Takes the first `n` leading bits off `t`, if it has that many: gives them
    /// followed by `x`, which has none, and the rest.
    pub fn split_at(&self, t: Id, n: u32, x: Id) -> (r: Option<(Id, Id)>)
        requires self.ok(), self.has(t), self.has(x), x.word() == 1, n <= 63,
        ensures r matches Some((front, rest)) ==> self.has(front) && self.has(rest)
            && exists|bits: Bits| bits.len() == n
                && self.at(t) == #[trigger] with_bits(bits, self.at(rest))
                && self.at(front) == with_bits(bits, self.at(x)),
    {
        let (word, rest) = self.take_bits(t, n)?;
        proof {
            lemma_pow2_strictly_increases(n as nat, 64);
            lemma2_to64_rest();
            lemma2_to64();
            vstd::bits::lemma_u64_shl_is_mul(1, n as u64);
            lemma_pow2_adds(n as nat, 1);
            if n < 63 { lemma_pow2_strictly_increases(n as nat + 1, 64); }
            words::marked_front(word as nat, n as nat, 1);
            assert(1 * pow2(n as nat) == pow2(n as nat));
            assert(marked(1) =~= seq![]);
            words::lowest_len(word as nat, n as nat);
        }
        let front = Id { bits: word + (1u64 << n), entry: x.entry };
        proof {
            let bits = lowest(word as nat, n as nat);
            assert(marked(front.bits as nat) =~= bits);
            assert(self.at(x) == entry_term(self.entries@, x.entry as nat));
            assert(self.at(front) == with_bits(bits, self.at(x)));
        }
        Some((front, rest))
    }

    /// Follow the path once, keeping the parents needed to rebuild the term.
    pub fn focus(&self, t: Id, path: &[Step]) -> (r: Option<(Id, Context)>)
        requires self.ok(), self.has(t),
        ensures match r {
            Some((u, context)) => self.has(u) && context.ok(*self)
                && part(self.at(t), proof::path(path@)) == Some(self.at(u))
                && forall|new: language::Term| #[trigger] context.around(*self, new)
                    == replace(self.at(t), proof::path(path@), new),
            None => part(self.at(t), proof::path(path@)) is None,
        },
    {
        let mut parents: Vec<Parent> = Vec::new();
        let (mut u, mut i) = (t, 0);
        let count = path.len();
        let ghost (whole, all) = (self.at(t), proof::path(path@));
        proof { assert(all.skip(0) =~= all); }
        while i < count
            invariant
                i <= count, count == path@.len(),
                self.ok(), self.has(u),
                whole == self.at(t), all == proof::path(path@),
                forall|k: int| 0 <= k < parents@.len() ==> parent_ok(*self, #[trigger] parents@[k]),
                part(whole, all) == part(self.at(u), all.skip(i as int)),
                forall|new: language::Term| replace(whole, all, new)
                    == filled(*self, parents@, #[trigger] replace(self.at(u), all.skip(i as int), new)),
            decreases count - i,
        {
            let ghost (before, here, left) = (parents@, self.at(u), all.skip(i as int));
            let (parent, next, n) = if let Step::S = path[i] {
                // Go past up to 32 bits at once.
                let mut n: usize = 1;
                while n < 32 && n < count - i && is_s(&path[i + n])
                    invariant
                        1 <= n <= 32, i + n <= count, count == path@.len(),
                        forall|k: int| i <= k < i + n ==> path@[k] is S,
                    decreases 32 - n,
                {
                    n += 1;
                }
                proof {
                    assert forall|k: int| 0 <= k < n implies left[k] is S by {
                        assert(left[k] == proof::step(path@[i + k]));
                    }
                }
                match self.take_bits(u, n as u32) {
                    None => {
                        proof { too_few_bits(here, left, n as nat); }
                        return None;
                    }
                    Some((word, rest)) => {
                        proof {
                            let bits = lowest(word as nat, n as nat);
                            words::lowest_len(word as nat, n as nat);
                            past_bits(bits, self.at(rest), left);
                        }
                        (Parent::Bits(word, n as u32), rest, n)
                    }
                }
            } else {
                proof { assert(left[0] == proof::step(path@[i as int])); }
                match self.node(u) {
                    Node::Call(f, a, b) => if let Step::A = path[i] {
                        (Parent::First(f, b), a, 1)
                    } else {
                        (Parent::Second(f, a), b, 1)
                    },
                    _ => return None,
                }
            };
            parents.push(parent);
            proof {
                assert(parents@.drop_last() =~= before);
                assert(left.skip(n as int) =~= all.skip(i + n));
                assert(left.drop_first() =~= left.skip(1));
                assert forall|k: int| 0 <= k < parents@.len()
                    implies parent_ok(*self, #[trigger] parents@[k]) by {
                    if k < before.len() { assert(parents@[k] == before[k]); }
                }
                assert forall|new: language::Term| replace(whole, all, new) == filled(
                    *self, parents@, #[trigger] replace(self.at(next), all.skip(i + n), new),
                ) by {
                    assert(replace(here, left, new)
                        == parent_of(*self, parent, replace(self.at(next), left.skip(n as int), new)));
                }
            }
            u = next;
            i += n;
        }
        proof {
            assert(all.skip(i as int) =~= seq![]);
            assert forall|new: language::Term| #[trigger] filled(*self, parents@, new)
                == replace(whole, all, new) by {
                assert(replace(self.at(u), all.skip(i as int), new) == new);
            }
        }
        Some((u, Context(parents)))
    }

    /// Adds a term.
    pub fn add(&mut self, t: &Term) -> (r: Id)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == proof::term(*t),
    {
        let mut calls: Vec<Missing> = Vec::new();
        let mut next = t;
        proof { self.grew_nothing(); }
        loop
            invariant
                self.ok(), self.grew(*old(self)),
                forall|i: int| 0 <= i < calls@.len() ==> missing_ok(*self, #[trigger] calls@[i]),
                finished(*self, calls@, proof::term(*next)) == proof::term(*t),
            decreases left_to_add(calls@) + size(*next),
        {
            let ghost before = *self;
            let ghost here = *next;
            let tail = match &next.tail {
                Tail::E => self.e(),
                Tail::Var(x) => self.var(*x),
                Tail::Call(_, a, b) => {
                    let ghost was = calls@;
                    calls.push(Missing::Both(next, b));
                    proof {
                        assert(calls@.drop_last() =~= was);
                        assert forall|i: int| 0 <= i < calls@.len()
                            implies missing_ok(*self, #[trigger] calls@[i]) by {
                            if i < was.len() { assert(calls@[i] == was[i]); }
                        }
                    }
                    next = a;
                    continue;
                }
            };
            let ghost middle = *self;
            // This ends a term, and every call that it is the last part of.
            let mut id = self.bits(&next.bits, tail);
            proof {
                self.grew_twice(middle, before);
                self.grew_twice(before, *old(self));
                still_missing(before, *self, calls@, proof::term(here));
                assert(self.at(id) == proof::term(here));
            }
            let ghost left_before = left_to_add(calls@);
            let mut more = false;
            while !more
                invariant
                    self.ok(), self.grew(*old(self)), self.has(id),
                    forall|i: int| 0 <= i < calls@.len() ==> missing_ok(*self, #[trigger] calls@[i]),
                    !more ==> finished(*self, calls@, self.at(id)) == proof::term(*t),
                    more ==> finished(*self, calls@, proof::term(*next)) == proof::term(*t),
                    left_to_add(calls@) + (if more { size(*next) } else { 0 }) <= left_before,
                decreases calls@.len(), !more as int,
            {
                let ghost (before, was) = (*self, calls@);
                match calls.pop() {
                    None => return id,
                    Some(missing) => {
                        proof {
                            assert(missing == was.last() && calls@ =~= was.drop_last());
                            assert forall|i: int| 0 <= i < calls@.len()
                                implies missing_ok(before, #[trigger] calls@[i]) by {
                                assert(calls@[i] == was[i]);
                            }
                            assert(missing_ok(before, missing));
                        }
                        match missing {
                            Missing::Both(call, b) => {
                                calls.push(Missing::Second(call, id));
                                proof { assert(calls@.drop_last() =~= was.drop_last()); }
                                next = b;
                                more = true;
                            }
                            Missing::Second(call, a) => {
                                let f = match call.tail { Tail::Call(f, ..) => f, _ => 0 };
                                let whole = self.call(f, a, id);
                                let ghost middle = *self;
                                id = self.bits(&call.bits, whole);
                                proof {
                                    self.grew_twice(middle, before);
                                    self.grew_twice(before, *old(self));
                                    still_missing(before, *self, calls@, self.at(id));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// A term written out as syntax, undoing `add`.
    #[verifier::rlimit(40)]
    pub fn term(&self, t: Id) -> (r: Term)
        requires self.ok(), self.has(t),
        ensures proof::term(r) == self.at(t),
    {
        let mut term = Builder::new();
        let mut todo: Vec<Id> = Vec::new();
        todo.push(t);
        let ghost all = encode_term(self.at(t));
        proof {
            assert(todo@.drop_last() =~= seq![]);
            assert(encode_all(*self, todo@) =~= all + encode_all(*self, seq![]));
            assert(all =~= term.so_far() + encode_all(*self, todo@));
        }
        loop
            invariant
                self.ok(), all == encode_term(self.at(t)),
                forall|i: int| 0 <= i < todo@.len() ==> self.has(#[trigger] todo@[i]),
                all == term.so_far() + encode_all(*self, todo@),
                todo@.len() > 0,
            decreases encode_all(*self, todo@).len(),
        {
            let ghost (was, so_far) = (todo@, term.so_far());
            let next = todo.pop().unwrap();
            let ghost rest = todo@;
            proof {
                assert(next == was.last() && rest =~= was.drop_last());
                assert forall|i: int| 0 <= i < rest.len() implies self.has(#[trigger] rest[i]) by {
                    assert(rest[i] == was[i]);
                }
            }
            let (bits, tail) = self.split_bits(next);
            proof { proof::encode_with_bits(bits@, self.at(tail)); }
            let ghost own = proof::literal(bits@);
            let head = match self.node(tail) {
                Node::Var(x) => Head::Var(x),
                Node::Call(f, a, b) => {
                    todo.push(b);
                    proof {
                        assert(todo@.drop_last() =~= rest);
                        assert(encode_all(*self, todo@)
                            == encode_term(self.at(b)) + encode_all(*self, rest));
                    }
                    let ghost one = todo@;
                    todo.push(a);
                    proof {
                        assert(todo@.drop_last() =~= one);
                        assert(encode_all(*self, todo@)
                            == encode_term(self.at(a)) + encode_all(*self, one));
                    }
                    Head::Call(f)
                }
                Node::E | Node::Bit(..) => Head::E,
            };
            let ghost atom = proof::encode_atom(bits@, head);
            proof {
                assert(encode_all(*self, was) =~= atom + encode_all(*self, todo@));
                assert(atom.len() > 0);
                assert(all =~= so_far + atom + encode_all(*self, todo@));
            }
            if let Some(term) = term.add(Atom { bits, head }) {
                proof {
                    let after = encode_all(*self, todo@);
                    assert(all =~= all + seq![]);
                    unique::term_unique(self.at(t), proof::term(term), seq![], after);
                }
                return term;
            }
            proof {
                if todo@.len() == 0 {
                    // Then the builder would have had the whole term.
                    assert(all + seq![] =~= term.so_far() + seq![]);
                    let (u, rest) = term.needs_a_term(self.at(t), seq![], seq![]);
                    assert(encode_term(u).len() > 0);
                }
            }
        }
    }
}

/// A call whose arguments aren't both added yet.
enum Missing<'a> {
    /// The call, and its second argument.
    Both(&'a Term, &'a Term),
    /// The call, and its first argument, once that is added.
    Second(&'a Term, Id),
}

spec fn missing_ok(store: Store, missing: Missing) -> bool {
    match missing {
        Missing::Both(call, b) => call.tail is Call && *call.tail->Call_2 == *b,
        Missing::Second(call, a) => call.tail is Call && store.has(a),
    }
}

/// A call, once t is what it was waiting for.
spec fn completed(store: Store, missing: Missing, t: language::Term) -> language::Term {
    match missing {
        Missing::Both(call, b) => with_bits(call.bits@, language::Term::Call(
            call.tail->Call_0, Box::new(t), Box::new(proof::term(*b)),
        )),
        Missing::Second(call, a) => with_bits(call.bits@, language::Term::Call(
            call.tail->Call_0, Box::new(store.at(a)), Box::new(t),
        )),
    }
}

/// All of them, from the last, starting with t.
spec fn finished(store: Store, calls: Seq<Missing>, t: language::Term) -> language::Term
    decreases calls.len(),
{
    if calls.len() == 0 {
        t
    } else {
        finished(store, calls.drop_last(), completed(store, calls.last(), t))
    }
}

proof fn still_missing(store: Store, more: Store, calls: Seq<Missing>, t: language::Term)
    requires
        more.grew(store),
        forall|i: int| 0 <= i < calls.len() ==> missing_ok(store, #[trigger] calls[i]),
    ensures
        finished(more, calls, t) == finished(store, calls, t),
        forall|i: int| 0 <= i < calls.len() ==> missing_ok(more, #[trigger] calls[i]),
    decreases calls.len(),
{
    if calls.len() > 0 {
        let (rest, last) = (calls.drop_last(), calls.last());
        assert forall|i: int| 0 <= i < rest.len() implies missing_ok(store, #[trigger] rest[i]) by {
            assert(rest[i] == calls[i]);
        }
        if let Missing::Second(_, a) = last { more.still(store, a); }
        still_missing(store, more, rest, completed(store, last, t));
        assert forall|i: int| 0 <= i < calls.len() implies missing_ok(more, #[trigger] calls[i]) by {
            if i < rest.len() { assert(calls[i] == rest[i]); }
        }
    }
}

/// The number of atoms in a term.
spec fn size(t: Term) -> nat
    decreases t,
{
    match t.tail {
        Tail::Call(_, a, b) => 1 + size(*a) + size(*b),
        _ => 1,
    }
}

spec fn left_to_add(calls: Seq<Missing>) -> nat
    decreases calls.len(),
{
    if calls.len() == 0 {
        0
    } else {
        left_to_add(calls.drop_last()) + match calls.last() {
            Missing::Both(_, b) => size(*b),
            Missing::Second(..) => 0,
        }
    }
}

/// The encodings of some terms, from the last to the first.
spec fn encode_all(store: Store, todo: Seq<Id>) -> Bits
    decreases todo.len(),
{
    if todo.len() == 0 {
        seq![]
    } else {
        encode_term(store.at(todo.last())) + encode_all(store, todo.drop_last())
    }
}

fn is_s(step: &Step) -> (r: bool)
    ensures r == (step is S),
{
    matches!(step, Step::S)
}

/// Where a collection moved each entry, if it kept it.
pub struct Moved(Vec<Option<u32>>);

impl Moved {
    /// Whether every term that was kept is the same where it is now.
    pub closed spec fn ok(self, before: Store, now: Store) -> bool {
        forall|i: int| 0 <= i < self.0@.len() ==> kept(before, now, i, #[trigger] self.0@[i])
    }

    /// Where a term is now, if it was kept.
    pub fn get(&self, t: Id) -> (r: Option<Id>)
        ensures r matches Some(u) ==> forall|before: Store, now: Store|
            #[trigger] self.ok(before, now) && before.has(t)
                ==> now.has(u) && now.at(u) == before.at(t),
    {
        if t.entry as usize >= self.0.len() {
            return None;
        }
        let entry = self.0[t.entry as usize]?;
        Some(Id { bits: t.bits, entry })
    }
}

/// Whether an entry that moved is the root of the same term.
spec fn kept(before: Store, now: Store, i: int, moved: Option<u32>) -> bool {
    moved matches Some(j) ==> j < now.entries@.len()
        && entry_term(now.entries@, j as nat) == entry_term(before.entries@, i as nat)
}

impl Finder {
    #[verifier::external_body]
    fn new() -> Finder {
        Finder::default()
    }

    /// Forgets all entries.
    #[verifier::external_body]
    fn clear(&mut self) {
        self.0.clear();
    }
}

impl Store {
    /// Drops every entry that is not part of one of `roots`, and renumbers
    /// the rest. Terms from before must be updated with the result.
    pub fn collect(&mut self, roots: &Vec<Id>) -> (moved: Moved)
        requires old(self).ok(),
        ensures final(self).ok(), moved.ok(*old(self), *final(self)),
    {
        let count = self.entries.len();
        let mut keep: Vec<bool> = Vec::new();
        while keep.len() < count
            invariant keep@.len() <= count,
            decreases count - keep.len(),
        {
            keep.push(false);
        }
        let mut i = 0;
        while i < roots.len()
            invariant keep@.len() == count, i <= roots@.len(),
            decreases roots@.len() - i,
        {
            mark(&mut keep, roots[i].entry);
            i += 1;
        }
        // A term's parts are always added before it. So going down from the
        // newest entry reaches each one after everything it is part of...
        let mut i = count;
        while i > 0
            invariant
                self.entries.is_whole(), keep@.len() == count, i <= count, count == self.entries@.len(),
            decreases i,
        {
            i -= 1;
            if keep[i] {
                match self.entries.shape(i) {
                    Shape::Block(_, rest) => mark(&mut keep, rest),
                    Shape::Call(_, a, b) => {
                        mark(&mut keep, a.entry);
                        mark(&mut keep, b.entry);
                    }
                    _ => {}
                }
            }
        }
        // ...and going back up reaches each one after its parts.
        // The finder keeps its space, which it will likely need.
        let mut from = Entries::new();
        std::mem::swap(&mut self.entries, &mut from);
        self.finder.clear();
        let ghost before = *old(self);
        let mut moved = Moved(Vec::new());
        let mut i = 0;
        while i < count
            invariant
                from.is_whole(),
                count == from@.len(), keep@.len() == count, i <= count,
                from@ == before.entries@, before.ok(),
                self.ok(), moved.0@.len() == i, moved.ok(before, *self),
            decreases count - i,
        {
            let ghost middle = *self;
            proof { assert(entry_ok(from@, i as int)); self.grew_nothing(); }
            // The shape with its parts where they are now. They were all kept.
            let shape = if !keep[i] {
                None
            } else {
                match from.shape(i) {
                    Shape::Block(bits, rest) => match moved.0[rest as usize] {
                        Some(rest) => Some(Shape::Block(bits, rest)),
                        None => None,
                    },
                    Shape::Call(f, a, b) => match (moved.get(a), moved.get(b)) {
                        (Some(a), Some(b)) => Some(Shape::Call(f, a, b)),
                        _ => None,
                    },
                    shape => Some(shape),
                }
            };
            let to = match shape {
                None => None,
                Some(shape) => {
                    proof {
                        match from@[i as int].shape {
                            Shape::Block(_, rest) => {
                                assert(kept(before, middle, rest as int, moved.0@[rest as int]));
                            }
                            Shape::Call(_, a, b) => {
                                assert(kept(before, middle, a.entry as int, moved.0@[a.entry as int]));
                                assert(kept(before, middle, b.entry as int, moved.0@[b.entry as int]));
                            }
                            _ => {}
                        }
                    }
                    let to = self.intern(shape);
                    proof {
                        assert(entry_ok(self.entries@, to as int));
                        match shape {
                            Shape::Block(_, rest) => {
                                same_entry(middle.entries@, self.entries@, rest as nat);
                            }
                            Shape::Call(_, a, b) => {
                                same_entry(middle.entries@, self.entries@, a.entry as nat);
                                same_entry(middle.entries@, self.entries@, b.entry as nat);
                            }
                            _ => {}
                        }
                    }
                    Some(to)
                }
            };
            let ghost was = moved.0@;
            moved.0.push(to);
            proof {
                assert forall|k: int| 0 <= k < moved.0@.len()
                    implies kept(before, *self, k, #[trigger] moved.0@[k]) by {
                    if k < was.len() {
                        assert(kept(before, middle, k, was[k]));
                        if let Some(j) = was[k] {
                            same_entry(middle.entries@, self.entries@, j as nat);
                        }
                    }
                }
            }
            i += 1;
        }
        moved
    }
}

fn mark(keep: &mut Vec<bool>, i: u32)
    ensures final(keep)@.len() == old(keep)@.len(),
{
    if (i as usize) < keep.len() {
        keep[i as usize] = true;
    }
}

/// A substitution: the variables it binds, and to what.
#[derive(Clone, Debug, PartialEq)]
#[verifier::external_derive]
pub struct Subst {
    map: BTreeMap<u32, Id>,
}

broadcast use vstd::std_specs::btree::group_btree_axioms;

impl Subst {
    pub closed spec fn ok(self, store: Store) -> bool {
        &&& btree_map_wf(&self.map)
        &&& forall|x: u32| #[trigger] self.map@.contains_key(x) ==> store.has(self.map@[x])
    }

    /// The terms that this binds variables to.
    pub closed spec fn bindings(self, store: Store) -> Bindings {
        Map::new(self.map@.dom(), |x: u32| store.at(self.map@[x]))
    }

    pub fn new() -> (s: Subst)
        ensures forall|store: Store| #[trigger] s.ok(store)
            && s.bindings(store) == Map::<u32, language::Term>::empty(),
    {
        let s = Subst { map: BTreeMap::new() };
        proof {
            assert forall|store: Store| #[trigger] s.ok(store)
                && s.bindings(store) == Map::<u32, language::Term>::empty() by {
                assert(s.bindings(store) =~= Map::<u32, language::Term>::empty());
            }
        }
        s
    }

    /// One binding.
    pub fn one(x: u32, t: Id) -> (s: Subst)
        ensures forall|store: Store| #[trigger] store.has(t) ==> s.ok(store)
            && s.bindings(store) == map![x => store.at(t)],
    {
        let mut s = Subst::new();
        let ghost before = s;
        proof { assert(s.ok(arbitrary::<Store>())); }
        s.bind(x, t);
        proof {
            assert forall|store: Store| #[trigger] store.has(t) implies s.ok(store)
                && s.bindings(store) == map![x => store.at(t)] by {
                assert(before.ok(store));
                assert(before.bindings(store).dom() =~= Set::<u32>::empty());
                assert(s.bindings(store) =~= map![x => store.at(t)]);
            }
        }
        s
    }

    fn get(&self, x: u32) -> (t: Option<Id>)
        requires btree_map_wf(&self.map),
        ensures match t {
            Some(t) => self.map@.contains_key(x) && self.map@[x] == t,
            None => !self.map@.contains_key(x),
        },
    {
        match self.map.get(&x) {
            Some(t) => Some(*t),
            None => None,
        }
    }

    fn bind(&mut self, x: u32, t: Id)
        requires btree_map_wf(&old(self).map),
        ensures btree_map_wf(&final(self).map), final(self).map@ == old(self).map@.insert(x, t),
    {
        self.map.insert(x, t);
    }

    /// It means the same in a store that has grown.
    pub proof fn still(self, store: Store, more: Store)
        requires self.ok(store), more.grew(store),
        ensures self.ok(more), self.bindings(more) == self.bindings(store),
    {
        assert forall|x: u32| #[trigger] self.map@.contains_key(x)
            implies more.has(self.map@[x]) && more.at(self.map@[x]) == store.at(self.map@[x]) by {
            more.still(store, self.map@[x]);
        }
        assert(self.bindings(more) =~= self.bindings(store));
    }
}

impl Store {
    /// How many entries the table has.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn new() -> (store: Store)
        ensures store.ok(),
    {
        Store { entries: Entries::new(), finder: Finder::new() }
    }
}

impl Key for Id {
    fn same(&self, other: &Id) -> bool {
        self.bits == other.bits && self.entry == other.entry
    }
}

/// The call `fN a b`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::external_derive]
pub struct Call {
    pub f: u32,
    pub a: Id,
    pub b: Id,
}

impl Key for Call {
    fn same(&self, other: &Call) -> bool {
        self.f == other.f && self.a.same(&other.a) && self.b.same(&other.b)
    }
}


/// Two terms.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::external_derive]
pub struct Pair(pub Id, pub Id);

impl Key for Pair {
    fn same(&self, other: &Pair) -> bool {
        self.0.same(&other.0) && self.1.same(&other.1)
    }
}

/// What is left to do in `pattern_match`.
enum Task {
    /// Match a pattern with a term.
    Match(Id, Id),
    /// Make sure that two terms are the same.
    Same(Id, Id),
    /// Remember that these match. Everything about them has been done.
    Matched(Id, Id),
}

spec fn task_ok(store: Store, task: Task) -> bool {
    match task {
        Task::Match(a, b) | Task::Same(a, b) | Task::Matched(a, b) => store.has(a) && store.has(b),
    }
}

/// The bindings after all tasks, from the last, if they succeed.
spec fn outcome(store: Store, tasks: Seq<Task>, bindings: Bindings) -> Option<Bindings>
    decreases tasks.len(),
{
    if tasks.len() == 0 {
        Some(bindings)
    } else {
        let rest = tasks.drop_last();
        match tasks.last() {
            Task::Match(p, t) => match matching(store.at(p), store.at(t), bindings) {
                Some(more) => outcome(store, rest, more),
                None => None,
            },
            Task::Same(a, b) =>
                if store.at(a) == store.at(b) { outcome(store, rest, bindings) } else { None },
            Task::Matched(..) => outcome(store, rest, bindings),
        }
    }
}

/// Whether each `Matched` is right, by the time that it's reached.
spec fn matched_ok(store: Store, tasks: Seq<Task>, bindings: Bindings) -> bool
    decreases tasks.len(),
{
    tasks.len() > 0 ==> {
        let rest = tasks.drop_last();
        match tasks.last() {
            Task::Match(p, t) => matching(store.at(p), store.at(t), bindings) matches Some(more)
                ==> matched_ok(store, rest, more),
            Task::Same(a, b) => store.at(a) == store.at(b) ==> matched_ok(store, rest, bindings),
            Task::Matched(p, t) => matching(store.at(p), store.at(t), bindings) == Some(bindings)
                && matched_ok(store, rest, bindings),
        }
    }
}

/// How much work a task is, at most.
spec fn work(store: Store, task: Task) -> nat {
    match task {
        Task::Match(_, t) => 4 * proof::size(store.at(t)) + 2,
        Task::Same(_, t) => 4 * proof::size(store.at(t)) + 1,
        Task::Matched(..) => 1,
    }
}

spec fn all_work(store: Store, tasks: Seq<Task>) -> nat
    decreases tasks.len(),
{
    if tasks.len() == 0 { 0 } else { all_work(store, tasks.drop_last()) + work(store, tasks.last()) }
}


impl Store {
    /// Adds a task, about terms in this store.
    fn push_task(&self, tasks: &mut Vec<Task>, task: Task)
        requires
            task_ok(*self, task),
            forall|i: int| 0 <= i < old(tasks)@.len() ==> task_ok(*self, #[trigger] old(tasks)@[i]),
        ensures
            final(tasks)@.len() > 0, final(tasks)@.last() == task,
            final(tasks)@.drop_last() == old(tasks)@,
            forall|i: int| 0 <= i < final(tasks)@.len() ==> task_ok(*self, #[trigger] final(tasks)@[i]),
    {
        tasks.push(task);
        proof {
            assert(tasks@.drop_last() =~= old(tasks)@);
            assert forall|i: int| 0 <= i < tasks@.len() implies task_ok(*self, #[trigger] tasks@[i]) by {
                if i < old(tasks)@.len() { assert(tasks@[i] == old(tasks)@[i]); }
            }
        }
    }

    /// Matches pattern `p` against `t`, returning the bindings under which
    /// `p` is identical to `t`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    pub fn pattern_match(&self, p: Id, t: Id) -> (r: Option<Subst>)
        requires self.ok(), self.has(p), self.has(t),
        ensures match r {
            Some(s) => s.ok(*self)
                && matching(self.at(p), self.at(t), Map::empty()) == Some(s.bindings(*self)),
            None => matching(self.at(p), self.at(t), Map::empty()) is None,
        },
    {
        let mut s = Subst::new();
        let mut seen: Table<Pair, ()> = Table::new();
        let mut tasks: Vec<Task> = Vec::new();
        self.push_task(&mut tasks, Task::Match(p, t));
        let ghost whole = matching(self.at(p), self.at(t), Map::empty());
        proof {
            assert(s.ok(*self));
            reveal_with_fuel(outcome, 2);
            reveal_with_fuel(matched_ok, 2);
            reveal_with_fuel(all_work, 2);
        }
        while tasks.len() > 0
            invariant
                self.ok(), s.ok(*self), seen.ok(),
                forall|i: int| 0 <= i < tasks@.len() ==> task_ok(*self, #[trigger] tasks@[i]),
                whole == matching(self.at(p), self.at(t), Map::empty()),
                outcome(*self, tasks@, s.bindings(*self)) == whole,
                matched_ok(*self, tasks@, s.bindings(*self)),
                forall|k: Pair, v: ()| #[trigger] seen.has(k, v)
                    ==> matching(self.at(k.0), self.at(k.1), s.bindings(*self)) == Some(s.bindings(*self)),
            decreases all_work(*self, tasks@),
        {
            let ghost (was, now) = (tasks@, s.bindings(*self));
            let task = tasks.pop().unwrap();
            let ghost rest = tasks@;
            proof {
                assert(task == was.last() && rest =~= was.drop_last());
                assert(task_ok(*self, task));
                // Up to three tasks take the place of one.
                reveal_with_fuel(outcome, 4);
                reveal_with_fuel(matched_ok, 4);
                reveal_with_fuel(all_work, 4);
                assert forall|i: int| 0 <= i < rest.len() implies task_ok(*self, #[trigger] rest[i]) by {
                    assert(rest[i] == was[i]);
                }
            }
            match task {
                Task::Matched(p, t) => seen.insert(Pair(p, t), ()),
                Task::Same(a, b) => {
                    if a.same(&b) {
                        continue;
                    }
                    match (self.node(a), self.node(b)) {
                        (Node::E, Node::E) => {}
                        (Node::Var(x), Node::Var(y)) if x == y => {}
                        (Node::Bit(c, a), Node::Bit(d, b)) if c == d => {
                            self.push_task(&mut tasks, Task::Same(a, b));
                        }
                        (Node::Call(f, a1, a2), Node::Call(g, b1, b2)) if f == g => {
                            self.push_task(&mut tasks, Task::Same(a2, b2));
                            self.push_task(&mut tasks, Task::Same(a1, b1));
                        }
                        _ => return None,
                    }
                }
                Task::Match(p, t) => {
                    if p.same(&t) && self.is_closed(p) {
                        proof { proof::matches_itself(self.at(p), now); }
                        continue;
                    }
                    if seen.get(&Pair(p, t)).is_some() {
                        continue;
                    }
                    match (self.node(p), self.node(t)) {
                        (Node::Var(x), _) => match s.get(x) {
                            Some(u) => {
                                proof { assert(now[x] == self.at(u)); }
                                self.push_task(&mut tasks, Task::Same(u, t));
                            }
                            None => {
                                s.bind(x, t);
                                proof {
                                    let more = s.bindings(*self);
                                    assert(more =~= now.insert(x, self.at(t)));
                                    assert forall|k: Pair, v: ()| #[trigger] seen.has(k, v)
                                        implies matching(self.at(k.0), self.at(k.1), more) == Some(more) by {
                                        proof::still_matches(self.at(k.0), self.at(k.1), now, more);
                                    }
                                }
                            }
                        },
                        (Node::E, Node::E) => {}
                        (Node::Bit(b, p), Node::Bit(c, t)) if b == c => {
                            self.push_task(&mut tasks, Task::Match(p, t));
                        }
                        (Node::Call(f, p1, p2), Node::Call(g, t1, t2)) if f == g => {
                            proof { proof::matches_again(self.at(p), self.at(t), now); }
                            self.push_task(&mut tasks, Task::Matched(p, t));
                            self.push_task(&mut tasks, Task::Match(p2, t2));
                            self.push_task(&mut tasks, Task::Match(p1, t1));
                        }
                        _ => return None,
                    }
                }
            }
        }
        Some(s)
    }

    /// Applies `s` to `t`, replacing all bound variables simultaneously.
    /// Variables it doesn't bind map to themselves.
    pub fn subst(&mut self, t: Id, s: &Subst) -> (r: Id)
        requires old(self).ok(), old(self).has(t), s.ok(*old(self)),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == subst(old(self).at(t), s.bindings(*old(self))),
        decreases 1nat, 0nat,
    {
        self.rebuild(t, &How::Subst(s))
    }

    /// The induction hypothesis for a body of `fN`: with `p` in place of v1, and
    /// each recursive call replaced by `t`. If p is v1, that is with v1 replaced
    /// by the call's second argument, which has already been changed.
    pub fn hypothesis(&mut self, f: u32, p: Id, t: Id, body: Id) -> (r: Id)
        requires
            old(self).ok(), old(self).has(p), old(self).has(t), old(self).has(body),
            valid_body(old(self).at(body), f as nat, true),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r)
                == hypothesis(f, old(self).at(p), old(self).at(t), old(self).at(body)),
        decreases 3nat, 0nat,
    {
        let p_is_v1 = if let Node::Var(1) = self.node(p) { true } else { false };
        self.rebuild(body, &How::Hypothesis { f, p, t, p_is_v1 })
    }

    /// Rebuilds a term from the inside out. Each distinct call is rebuilt once,
    /// and a part without variables stays as it is.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(150)]
    fn rebuild(&mut self, t: Id, how: &How) -> (r: Id)
        requires
            old(self).ok(), old(self).has(t), how.ok(*old(self)),
            how.may_change(old(self).at(t)),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == how.changed(*old(self), old(self).at(t)),
        decreases how.rank(), 1nat,
    {
        let ghost first = *self;
        // What each call so far, without leading bits, became.
        let mut done: Table<Id, Id> = Table::new();
        let mut calls: Vec<Rebuilding> = Vec::new();
        let mut next = t;
        proof { self.grew_nothing(); }
        loop
            invariant
                self.ok(), self.grew(first), first == *old(self), self.has(next), how.ok(first),
                how.may_change(self.at(next)),
                done.ok(), done_ok(*self, done, *how, first),
                all_rebuilding_ok(*self, calls@, *how, first),
                waiting(*self, calls@, self.at(next), first.at(t)),
            decreases left_to_rebuild(*self, calls@) + proof::size(self.at(next)),
        {
            let ghost (before, here) = (*self, self.at(next));
            let head = self.skip_bits(next);
            let ghost bits = lead(here, self.at(head));
            proof {
                how.changed_bits(first, bits, self.at(head));
                proof::size_with_bits(bits, self.at(head));
            }
            // What `next` becomes, unless it's a call that isn't done yet.
            let mut new = next;
            if self.is_closed(next) {
                proof { how.changed_closed(first, here); self.grew_nothing(); }
            } else {
                let new_head = match self.node(head) {
                    Node::Var(x) => {
                        proof { how.still_ok(first, *self); }
                        match self.changed_var(how, x) {
                            Some(u) => u,
                            None => head,
                        }
                    }
                    Node::Call(_, a, b) => match done.get(&head) {
                        Some(new) => new,
                        None => {
                            let ghost was = calls@;
                            calls.push(Rebuilding::First(next, head, b));
                            proof { pushed(*self, was, calls@, *how, first); }
                            next = a;
                            continue;
                        }
                    },
                    _ => head,
                };
                new = self.copy_bits(next, new_head);
                proof { same_bits(before, *self, next, head, new, new_head, bits); }
            }
            // The part of t that `new` comes from. It may be a call's last argument.
            let ghost mut part = here;
            proof {
                self.grew_twice(before, first);
                still_done(before, *self, done, *how, first);
                still_rebuilding(before, *self, calls@, *how, first, here);
            }
            let ghost left = left_to_rebuild(*self, calls@);
            let mut more = false;
            while !more
                invariant
                    self.ok(), self.grew(first), self.has(new), first == *old(self), how.ok(first),
                    done.ok(), done_ok(*self, done, *how, first),
                    all_rebuilding_ok(*self, calls@, *how, first),
                    !more ==> self.at(new) == how.changed(first, part)
                        && waiting(*self, calls@, part, first.at(t)),
                    more ==> self.has(next) && how.may_change(self.at(next))
                        && waiting(*self, calls@, self.at(next), first.at(t)),
                    left_to_rebuild(*self, calls@)
                        + (if more { proof::size(self.at(next)) } else { 0 }) <= left,
                decreases calls@.len(), !more as int,
            {
                let ghost (before, was) = (*self, calls@);
                match calls.pop() {
                    None => return new,
                    Some(call) => {
                        proof { popped(*self, was, calls@, *how, first); }
                        match call {
                            Rebuilding::First(whole, head, b) => {
                                let ghost rest = calls@;
                                calls.push(Rebuilding::Second(whole, head, new));
                                proof { pushed(*self, rest, calls@, *how, first); }
                                next = b;
                                more = true;
                            }
                            Rebuilding::Second(whole, head, a) => {
                                proof { how.still_ok(first, *self); }
                                let new_head = self.changed_call(how, head, a, new);
                                let ghost middle = *self;
                                proof {
                                    still_done(before, middle, done, *how, first);
                                    middle.still(before, whole);
                                    middle.still(before, head);
                                }
                                done.insert(head, new_head);
                                new = self.copy_bits(whole, new_head);
                                proof {
                                    let bits = lead(middle.at(whole), middle.at(head));
                                    same_bits(middle, *self, whole, head, new, new_head, bits);
                                    how.changed_bits(first, bits, middle.at(head));
                                    part = middle.at(whole);
                                    self.grew_twice(middle, before);
                                    self.grew_twice(before, first);
                                    still_done(middle, *self, done, *how, first);
                                    still_rebuilding(before, *self, calls@, *how, first, part);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// What a variable changes to, if it does.
    fn changed_var(&self, how: &How, x: u32) -> (r: Option<Id>)
        requires how.ok(*self),
        ensures match r {
            Some(u) => self.has(u) && self.at(u) == how.changed(*self, language::Term::Var(x)),
            None => how.changed(*self, language::Term::Var(x)) == language::Term::Var(x),
        },
    {
        match how {
            How::Subst(s) => match s.get(x) {
                Some(u) => {
                    proof { assert(s.bindings(*self)[x] == self.at(u)); }
                    Some(u)
                }
                None => None,
            },
            How::Hypothesis { p, .. } => if x == 1 { Some(*p) } else { None },
        }
    }

    /// What a call changes to, given what its arguments did.
    #[verifier::rlimit(40)]
    fn changed_call(&mut self, how: &How, call: Id, a: Id, b: Id) -> (r: Id)
        requires
            old(self).ok(), old(self).has(call), old(self).has(a), old(self).has(b),
            how.ok(*old(self)),
            old(self).at(call) matches language::Term::Call(_, x, y)
                && old(self).at(a) == how.changed(*old(self), *x)
                && old(self).at(b) == how.changed(*old(self), *y),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).has(r),
            final(self).at(r) == how.changed(*old(self), old(self).at(call)),
        decreases how.rank(), 0nat,
    {
        proof { self.grew_nothing(); }
        let g = match self.node(call) { Node::Call(g, ..) => g, _ => 0 };
        if let How::Hypothesis { f, t, p_is_v1, .. } = how {
            if g == *f {
                if !*p_is_v1 {
                    return *t;
                }
                let s = Subst::one(1, b);
                return self.subst(*t, &s);
            }
        }
        self.call(g, a, b)
    }
}

/// Something to check of every part of a term.
#[derive(Clone, Copy)]
#[verifier::external_derive]
pub enum Check {
    /// It can be the base of `fN`: `valid_body`.
    Base(u32),
    /// It can be a step of `fN`: `valid_body` too.
    Step(u32),
    /// It has no v0.
    NoV0,
    /// Its calls of `fN` have v1 as their second argument: `passes_v1`.
    PassesV1(u32),
}

impl Check {
    pub open spec fn holds(self, t: language::Term) -> bool {
        match self {
            Check::Base(n) => valid_body(t, n as nat, false),
            Check::Step(n) => valid_body(t, n as nat, true),
            Check::NoV0 => !has_v0(t),
            Check::PassesV1(f) => passes_v1(t, f),
        }
    }
}

impl Store {
    /// Whether a term passes a check. This looks at every part, however often it
    /// is there, so it's for terms that were written out.
    pub fn passes(&self, t: Id, check: Check) -> (r: bool)
        requires self.ok(), self.has(t),
        ensures r ==> check.holds(self.at(t)),
    {
        let mut todo: Vec<Id> = Vec::new();
        todo.push(t);
        proof { assert(todo@[0] == t); }
        while todo.len() > 0
            invariant
                self.ok(), self.has(t),
                forall|i: int| 0 <= i < todo@.len() ==> self.has(#[trigger] todo@[i]),
                (forall|i: int| 0 <= i < todo@.len() ==> check.holds(self.at(#[trigger] todo@[i])))
                    ==> check.holds(self.at(t)),
            decreases sizes(*self, todo@),
        {
            let ghost was = todo@;
            let next = todo.pop().unwrap();
            let ghost rest = todo@;
            proof {
                assert(rest =~= was.drop_last() && next == was.last());
                assert forall|i: int| 0 <= i < rest.len() implies self.has(#[trigger] rest[i]) by {
                    assert(rest[i] == was[i]);
                }
            }
            match self.node(next) {
                Node::E => {}
                Node::Var(x) => {
                    let ok = match check {
                        Check::Base(_) => x == 1,
                        Check::Step(_) => x <= 1,
                        Check::NoV0 => x != 0,
                        Check::PassesV1(_) => true,
                    };
                    if !ok {
                        return false;
                    }
                }
                Node::Bit(_, u) => {
                    todo.push(u);
                    proof {
                        assert(todo@.drop_last() =~= rest);
                        assert(sizes(*self, todo@) == sizes(*self, rest) + proof::size(self.at(u)));
                    }
                }
                Node::Call(g, a, b) => {
                    let ok = match check {
                        Check::Base(n) => g < n,
                        // Guarded calls: a recursive call's first argument is
                        // exactly v0.
                        Check::Step(n) => g < n
                            || g == n && match self.node(a) { Node::Var(0) => true, _ => false },
                        Check::NoV0 => true,
                        Check::PassesV1(f) => g != f
                            || match self.node(b) { Node::Var(1) => true, _ => false },
                    };
                    if !ok {
                        return false;
                    }
                    todo.push(a);
                    let ghost one = todo@;
                    todo.push(b);
                    proof {
                        assert(one.drop_last() =~= rest);
                        assert(todo@.drop_last() =~= one);
                        assert(sizes(*self, one) == sizes(*self, rest) + proof::size(self.at(a)));
                        assert(sizes(*self, todo@) == sizes(*self, one) + proof::size(self.at(b)));
                    }
                }
            }
            proof {
                // If what is left passes, so did all of what was left before.
                let n = rest.len() as int;
                if forall|i: int| 0 <= i < todo@.len() ==> check.holds(self.at(#[trigger] todo@[i])) {
                    assert forall|i: int| 0 <= i < was.len() implies
                        check.holds(self.at(#[trigger] was[i])) by {
                        if i < n {
                            assert(todo@[i] == rest[i]);
                        } else {
                            if todo@.len() > n { assert(check.holds(self.at(todo@[n]))); }
                            if todo@.len() > n + 1 { assert(check.holds(self.at(todo@[n + 1]))); }
                        }
                    }
                }
            }
        }
        true
    }
}

spec fn sizes(store: Store, todo: Seq<Id>) -> nat
    decreases todo.len(),
{
    if todo.len() == 0 { 0 } else { sizes(store, todo.drop_last()) + proof::size(store.at(todo.last())) }
}

/// What `rebuild` is for.
enum How<'a> {
    /// Applying a substitution.
    Subst(&'a Subst),
    /// The induction hypothesis for `fN`, with this parameter and term.
    Hypothesis { f: u32, p: Id, t: Id, p_is_v1: bool },
}

impl<'a> How<'a> {
    spec fn ok(self, store: Store) -> bool {
        match self {
            How::Subst(s) => s.ok(store),
            How::Hypothesis { p, t, p_is_v1, .. } => store.has(p) && store.has(t)
                && p_is_v1 == (store.at(p) == language::Term::Var(1)),
        }
    }

    /// What a term changes to.
    spec fn changed(self, store: Store, t: language::Term) -> language::Term {
        match self {
            How::Subst(s) => subst(t, s.bindings(store)),
            How::Hypothesis { f, p, t: u, .. } => hypothesis(f, store.at(p), store.at(u), t),
        }
    }

    /// Whether this is for such a term. A hypothesis is only for bodies.
    spec fn may_change(self, t: language::Term) -> bool {
        self matches How::Hypothesis { f, .. } ==> valid_body(t, f as nat, true)
    }

    /// A hypothesis uses a substitution.
    spec fn rank(self) -> nat {
        match self {
            How::Subst(_) => 0,
            How::Hypothesis { .. } => 2,
        }
    }

    proof fn still_ok(self, store: Store, more: Store)
        requires self.ok(store), more.grew(store),
        ensures self.ok(more), forall|t: language::Term| self.changed(more, t) == self.changed(store, t),
    {
        match self {
            How::Subst(s) => s.still(store, more),
            How::Hypothesis { p, t, .. } => {
                more.still(store, p);
                more.still(store, t);
            }
        }
    }

    proof fn changed_bits(self, store: Store, bits: Bits, end: language::Term)
        ensures
            self.changed(store, with_bits(bits, end)) == with_bits(bits, self.changed(store, end)),
            self.may_change(with_bits(bits, end)) == self.may_change(end),
        decreases bits.len(),
    {
        if bits.len() > 0 { self.changed_bits(store, bits.drop_first(), end); }
    }

    proof fn changed_closed(self, store: Store, t: language::Term)
        requires no_variables(t), self.may_change(t),
        ensures self.changed(store, t) == t,
        decreases t,
    {
        match t {
            language::Term::Bit(_, rest) => self.changed_closed(store, *rest),
            language::Term::Call(_, a, b) => {
                // So this isn't a recursive call, which would be for v0.
                assert(!no_variables(language::Term::Var(0)));
                self.changed_closed(store, *a);
                self.changed_closed(store, *b);
            }
            _ => {}
        }
    }
}

/// A call whose arguments aren't both rebuilt yet: with its leading bits, and
/// without.
enum Rebuilding {
    /// And its second argument.
    First(Id, Id, Id),
    /// And what its first argument became.
    Second(Id, Id, Id),
}

spec fn rebuilding_ok(store: Store, call: Rebuilding, how: How, first: Store) -> bool {
    match call {
        Rebuilding::First(whole, head, b) => store.has(whole) && store.has(b)
            && store.is_head(whole, head)
            && how.may_change(store.at(b))
            && (store.at(head) matches language::Term::Call(_, _, c) && *c == store.at(b)),
        Rebuilding::Second(whole, head, a) => store.has(whole) && store.has(a)
            && store.is_head(whole, head)
            && (store.at(head) matches language::Term::Call(_, c, _)
                && store.at(a) == how.changed(first, *c)),
    }
}

spec fn all_rebuilding_ok(store: Store, calls: Seq<Rebuilding>, how: How, first: Store) -> bool {
    forall|i: int| 0 <= i < calls.len() ==> rebuilding_ok(store, #[trigger] calls[i], how, first)
}

proof fn pushed(store: Store, was: Seq<Rebuilding>, now: Seq<Rebuilding>, how: How, first: Store)
    requires
        all_rebuilding_ok(store, was, how, first),
        now.len() == was.len() + 1, now == was.push(now.last()),
        rebuilding_ok(store, now.last(), how, first),
    ensures all_rebuilding_ok(store, now, how, first), now.drop_last() == was,
{
    assert(now.drop_last() =~= was);
}

proof fn popped(store: Store, was: Seq<Rebuilding>, now: Seq<Rebuilding>, how: How, first: Store)
    requires all_rebuilding_ok(store, was, how, first), was.len() > 0, now == was.drop_last(),
    ensures all_rebuilding_ok(store, now, how, first), rebuilding_ok(store, was.last(), how, first),
{
    assert forall|i: int| 0 <= i < now.len()
        implies rebuilding_ok(store, #[trigger] now[i], how, first) by {
        assert(now[i] == was[i]);
    }
}

/// Whether the last call is waiting for `part`, each of the others for the one
/// after it, and the first one is `whole`.
spec fn waiting(
    store: Store, calls: Seq<Rebuilding>, part: language::Term, whole: language::Term,
) -> bool
    decreases calls.len(),
{
    if calls.len() == 0 {
        part == whole
    } else {
        let (t, argument) = match calls.last() {
            Rebuilding::First(t, head, _) => (t, *store.at(head)->Call_1),
            Rebuilding::Second(t, head, _) => (t, *store.at(head)->Call_2),
        };
        argument == part && waiting(store, calls.drop_last(), store.at(t), whole)
    }
}

/// The bits that a term has in front of its head.
spec fn lead(t: language::Term, head: language::Term) -> Bits {
    choose|bits: Bits| t == #[trigger] with_bits(bits, head)
}

/// `copy_bits` moves just these bits.
proof fn same_bits(before: Store, now: Store, t: Id, head: Id, r: Id, end: Id, bits: Bits)
    requires
        !(before.at(head) is Bit),
        before.at(t) == with_bits(bits, before.at(head)),
        exists|b: Bits, h: language::Term| !(h is Bit)
            && before.at(t) == #[trigger] with_bits(b, h) && now.at(r) == with_bits(b, before.at(end)),
    ensures now.at(r) == with_bits(bits, before.at(end)),
{
    let (b, h) = choose|b: Bits, h: language::Term| !(h is Bit)
        && before.at(t) == #[trigger] with_bits(b, h) && now.at(r) == with_bits(b, before.at(end));
    proof::same_lead(bits, b, before.at(head), h);
}

spec fn done_ok(store: Store, done: Table<Id, Id>, how: How, first: Store) -> bool {
    forall|a: Id, new: Id| #[trigger] done.has(a, new)
        ==> store.has(a) && store.has(new) && store.at(new) == how.changed(first, store.at(a))
}

proof fn still_done(store: Store, more: Store, done: Table<Id, Id>, how: How, first: Store)
    requires more.grew(store), done_ok(store, done, how, first),
    ensures done_ok(more, done, how, first),
{
    assert forall|a: Id, new: Id| #[trigger] done.has(a, new) implies more.has(a)
        && more.has(new) && more.at(new) == how.changed(first, more.at(a)) by {
        more.still(store, a);
        more.still(store, new);
    }
}

proof fn still_rebuilding(
    store: Store, more: Store, calls: Seq<Rebuilding>, how: How, first: Store, part: language::Term,
)
    requires more.grew(store), all_rebuilding_ok(store, calls, how, first),
    ensures
        all_rebuilding_ok(more, calls, how, first),
        forall|whole: language::Term| waiting(store, calls, part, whole)
            ==> #[trigger] waiting(more, calls, part, whole),
        left_to_rebuild(more, calls) == left_to_rebuild(store, calls),
    decreases calls.len(),
{
    if calls.len() > 0 {
        let (rest, last) = (calls.drop_last(), calls.last());
        popped(store, calls, rest, how, first);
        match last {
            Rebuilding::First(whole, head, u) | Rebuilding::Second(whole, head, u) => {
                more.still(store, whole);
                more.still(store, head);
                more.still(store, u);
                still_rebuilding(store, more, rest, how, first, store.at(whole));
            }
        }
        assert(calls =~= rest.push(last));
        pushed(more, rest, calls, how, first);
        assert forall|whole: language::Term| waiting(store, calls, part, whole)
            implies #[trigger] waiting(more, calls, part, whole) by {
            match last {
                Rebuilding::First(t, _, _) | Rebuilding::Second(t, _, _) => {
                    assert(waiting(store, rest, store.at(t), whole));
                    assert(waiting(more, rest, store.at(t), whole));
                }
            }
        }
    }
}

spec fn left_to_rebuild(store: Store, calls: Seq<Rebuilding>) -> nat
    decreases calls.len(),
{
    if calls.len() == 0 {
        0
    } else {
        left_to_rebuild(store, calls.drop_last()) + match calls.last() {
            Rebuilding::First(_, _, b) => proof::size(store.at(b)),
            Rebuilding::Second(..) => 0,
        }
    }
}

/// The bits in some blocks, one after another.
spec fn all_blocks(blocks: Seq<u64>) -> Bits
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        seq![]
    } else {
        all_blocks(blocks.drop_last()) + lowest(blocks.last() as nat, 64)
    }
}

proof fn for_each_part(before: Seq<Entry>, now: Seq<Entry>, a: Id, count: nat)
    requires
        a.entry < before.len(),
        before.len() <= now.len(),
        now.take(before.len() as int) == before,
        entry_ok(before, a.entry as int),
        before[a.entry as int].fns <= count,
    ensures ({
        let t = with_bits(marked(a.bits as nat), entry_term(now, a.entry as nat));
        valid_term(t, count) && before[a.entry as int].closed == no_variables(t)
    }),
{
    let t = entry_term(now, a.entry as nat);
    same_entry(before, now, a.entry as nat);
    more_functions(t, before[a.entry as int].fns as nat, count);
    bits_facts(marked(a.bits as nat), t, count);
}

fn max(a: u64, b: u64) -> (c: u64)
    ensures c >= a, c >= b,
{
    if a > b { a } else { b }
}

fn same_shape(a: &Shape, b: &Shape) -> (same: bool)
    ensures same ==> a == b,
{
    match (a, b) {
        (Shape::E, Shape::E) => true,
        (Shape::Var(x), Shape::Var(y)) => *x == *y,
        (Shape::Block(x, r), Shape::Block(y, s)) => *x == *y && *r == *s,
        (Shape::Call(f, a, b), Shape::Call(g, c, d)) => *f == *g && a.bits == c.bits
            && a.entry == c.entry && b.bits == d.bits && b.entry == d.entry,
        _ => false,
    }
}

} // verus!

impl FromIterator<(u32, Id)> for Subst {
    fn from_iter<I: IntoIterator<Item = (u32, Id)>>(bindings: I) -> Subst {
        Subst { map: bindings.into_iter().collect() }
    }
}

impl Store {
    /// How many calls of `fN` there are in `t`, written out in full.
    pub fn count_calls(&self, t: Id, n: u32) -> usize {
        let (mut count, mut todo) = (0, vec![t]);
        while let Some(t) = todo.pop() {
            if let Node::Call(f, a, b) = self.node(self.skip_bits(t)) {
                count += usize::from(f == n);
                todo.extend([a, b]);
            }
        }
        count
    }

    /// Whether no call is in `t` twice, so that it shares no work that would be
    /// done again for each copy.
    pub fn shares_nothing(&self, t: Id) -> bool {
        let (mut seen, mut todo) = (HashSet::default(), vec![t]);
        while let Some(t) = todo.pop() {
            // A string can be long, but has no calls. Then there's no need to find its end.
            if self.fns(t) == 0 {
                continue;
            }
            let head = self.skip_bits(t);
            if let Node::Call(_, a, b) = self.node(head) {
                if !seen.insert(head) {
                    return false;
                }
                todo.extend([a, b]);
            }
        }
        true
    }
}

impl Store {
    /// How often a part of a term was put in, whether it was there already or not.
    pub fn times_added(&self) -> u64 {
        self.finder.0.asked
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entries_come_out_as_they_went_in() {
        assert_eq!(size_of::<Slot>(), 16);
        let id = |bits, entry| Id { bits, entry };
        let (large, small) = (id(u64::MAX, u32::MAX), id(1, 0));
        let mut entries = vec![
            Entry { shape: Shape::E, closed: true, fns: 0 },
            Entry { shape: Shape::Var(0), closed: false, fns: 0 },
            Entry { shape: Shape::Var(u32::MAX), closed: false, fns: 0 },
        ];
        for closed in [false, true] {
            for fns in [0, 1, 5, MANY - 1, MANY, u64::from(u32::MAX) + 1, u64::MAX] {
                entries.push(Entry { shape: Shape::Block(u64::MAX, u32::MAX), closed, fns });
                entries.push(Entry { shape: Shape::Block(0, 0), closed, fns });
                for f in [0, 1, 7, 0x1fff_ffff, 0x2000_0000, 0x7fff_ffff, u32::MAX] {
                    entries.push(Entry { shape: Shape::Call(f, large, small), closed, fns });
                    entries.push(Entry { shape: Shape::Call(f, small, large), closed, fns });
                }
            }
        }
        let mut list = Entries::new();
        let places: Vec<usize> = entries.iter().map(|&entry| {
            let place = list.len();
            list.push(entry);
            place
        }).collect();
        for (entry, &i) in entries.iter().zip(&places) {
            assert!(list.shape(i) == entry.shape, "{i}");
            assert_eq!(list.closed(i), entry.closed);
            let fns = if entry.fns < MANY { entry.fns } else { u64::MAX };
            assert_eq!(list.fns(i), fns);
            // The second slot of a call looks like an `E`.
            if let Shape::Call(..) = entry.shape {
                assert!(list.shape(i + 1) == Shape::E && list.closed(i + 1) && list.fns(i + 1) == 0);
            }
        }
    }
}
