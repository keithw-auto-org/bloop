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

use crate::hash::{HashMap, HashSet, Index};
use crate::term::{Atom, Builder, Head, Step, Tail, Term};
use crate::words;
#[cfg(verus_only)]
use crate::language::{self, Bits, encode_term};
#[cfg(verus_only)]
use crate::proof::{self, with_bits};
#[cfg(verus_only)]
use crate::unambiguous as unique;
#[cfg(verus_only)]
use crate::rules::{part, replace, valid_term};
#[cfg(verus_only)]
use crate::soundness::more_functions;
#[cfg(verus_only)]
use crate::words::{lowest, marked};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::arithmetic::power2::*;
#[cfg(verus_only)]
use vstd::prelude::*;
use std::borrow::Borrow;

verus! {

/// A term.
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

/// Finds an entry by its shape. What it says is always checked, so nothing here
/// has to be right.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
struct Finder(Index);

#[derive(Clone, Default)]
#[verifier::external_derive]
pub struct Store {
    entries: Vec<Entry>,
    finder: Finder,
}

impl Finder {
    /// Where the entry for `shape` may be. If this is `None`, it expects one to be
    /// added at the end.
    #[verifier::external_body]
    fn find_or_add(&mut self, shape: &Shape, entries: &Vec<Entry>) -> Option<u32> {
        self.0.find_or_add(shape, entries)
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
    &&& entries[i].closed ==> no_variables(t)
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
proof fn bits_twice(a: Bits, b: Bits, end: language::Term)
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
        forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] entry_ok(self.entries@, i)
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
            if (i as usize) < self.entries.len() && same_shape(&self.entries[i as usize].shape, &shape) {
                return i;
            }
        }
        let i = self.entries.len();
        if i >= u32::MAX as usize {
            too_many_terms();
        }
        let ghost before = self.entries@;
        let (closed, fns) = match shape {
            Shape::E => (true, 0),
            Shape::Var(_) => (false, 0),
            Shape::Block(_, rest) => {
                let rest = self.entries[rest as usize];
                (rest.closed, rest.fns)
            }
            Shape::Call(f, a, b) => {
                let (a, b) = (self.entries[a.entry as usize], self.entries[b.entry as usize]);
                (a.closed && b.closed, max(f as u64 + 1, max(a.fns, b.fns)))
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
                } else {
                    self.new_entry_ok(before);
                }
            }
        }
        i as u32
    }

    proof fn new_entry_ok(self, before: Seq<Entry>)
        requires
            self.entries@.len() == before.len() + 1,
            self.entries@.take(before.len() as int) == before,
            forall|k: int| 0 <= k < before.len() ==> #[trigger] entry_ok(before, k),
            ({
                let e = self.entries@.last();
                shape_ok(e.shape, before.len()) && match e.shape {
                    Shape::E => e.fns == 0,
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
        let e = now.last();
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
        match self.entries[t.entry as usize].shape {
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
        ensures closed ==> no_variables(self.at(t)),
    {
        proof {
            assert(entry_ok(self.entries@, t.entry as int));
            bits_facts(marked(t.bits as nat), entry_term(self.entries@, t.entry as nat), 0);
        }
        self.entries[t.entry as usize].closed
    }

    /// Every function in `t` is numbered below this.
    pub fn fns(&self, t: Id) -> (count: u64)
        requires self.ok(), self.has(t),
        ensures valid_term(self.at(t), count as nat),
    {
        let count = self.entries[t.entry as usize].fns;
        proof {
            assert(entry_ok(self.entries@, t.entry as int));
            bits_facts(marked(t.bits as nat), entry_term(self.entries@, t.entry as nat), count as nat);
        }
        count
    }

    /// Whether `t` has no variables or calls: just bits, then `e`.
    pub fn is_literal(&self, t: Id) -> bool
        requires self.ok(), self.has(t),
    {
        self.is_closed(t) && self.fns(t) == 0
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
            match self.entries[entry as usize].shape {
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
            match self.entries[entry as usize].shape {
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
            match self.entries[entry as usize].shape {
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
        match self.entries[t.entry as usize].shape {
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
        valid_term(t, count) && (before[a.entry as int].closed ==> no_variables(t))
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

impl Borrow<Shape> for Entry {
    fn borrow(&self) -> &Shape {
        &self.shape
    }
}


/// A substitution: the variables it binds, and to what.
pub type Subst = HashMap<u32, Id>;

/// Where a collection moved each entry, if it kept it.
pub struct Moved(Vec<Option<u32>>);

impl Moved {
    /// Where a term is now, if it was kept.
    pub fn get(&self, t: Id) -> Option<Id> {
        self.0[t.entry as usize].map(|entry| Id { entry, ..t })
    }
}

impl Store {
    /// How many entries the table has.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Drops every entry that is not part of one of `roots`, and renumbers
    /// the rest. Terms from before must be updated with the result.
    pub fn collect(&mut self, roots: impl IntoIterator<Item = Id>) -> Moved {
        let mut keep = vec![false; self.len()];
        roots.into_iter().for_each(|t| keep[t.entry as usize] = true);
        // A term's parts are always added before it. So going down from the
        // newest entry reaches each one after everything it is part of...
        for i in (0..self.len()).rev() {
            match self.entries[i].shape {
                Shape::Block(_, rest) if keep[i] => keep[rest as usize] = true,
                Shape::Call(_, a, b) if keep[i] => {
                    keep[a.entry as usize] = true;
                    keep[b.entry as usize] = true;
                }
                _ => {}
            }
        }
        // ...and going back up reaches each one after its parts.
        // The new index keeps the old one's space, which it will likely need.
        let old = std::mem::take(&mut self.entries);
        self.finder.0.clear();
        let mut moved = Moved(vec![None; keep.len()]);
        for (i, entry) in old.into_iter().enumerate().filter(|(i, _)| keep[*i]) {
            let part = |a| moved.get(a).expect("a kept term's parts are kept");
            let shape = match entry.shape {
                Shape::Block(bits, rest) => {
                    let rest = part(Id { bits: 1, entry: rest });
                    Shape::Block(bits, rest.entry)
                }
                Shape::Call(f, a, b) => Shape::Call(f, part(a), part(b)),
                shape => shape,
            };
            moved.0[i] = Some(self.intern(shape));
        }
        moved
    }

    /// Whether `ok` holds of every node in `t`.
    pub fn all(&self, t: Id, ok: impl Fn(Node) -> bool) -> bool {
        let (mut todo, mut seen) = (vec![t], HashSet::default());
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            let node = self.node(t);
            if !ok(node) {
                return false;
            }
            match node {
                Node::E | Node::Var(_) => {}
                Node::Bit(_, t) => todo.push(t),
                Node::Call(_, a, b) => todo.extend([a, b]),
            }
        }
        true
    }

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

    /// Applies `s` to `t`, replacing all bound variables simultaneously.
    /// Variables it doesn't bind map to themselves.
    pub fn subst(&mut self, t: Id, s: &Subst) -> Id {
        self.rebuild(t, |x| s.get(&x).copied(), |store, f, a, b| store.call(f, a, b))
    }

    /// Rebuilds `t` from the inside out. `var` gives what replaces a variable,
    /// if anything does, and `call` what replaces a call, given its rebuilt
    /// arguments. Each distinct call is rebuilt once. A part without
    /// variables stays as it is.
    pub fn rebuild(
        &mut self,
        t: Id,
        var: impl Fn(u32) -> Option<Id>,
        mut call: impl FnMut(&mut Store, u32, Id, Id) -> Id,
    ) -> Id {
        // What each call so far, without leading bits, became.
        let mut done = HashMap::default();
        let mut todo = Vec::new();
        let mut next = t;
        loop {
            // Rebuild a call once both arguments are, starting with those.
            let head = self.skip_bits(next);
            if let (Node::Call(f, a, b), false) = (self.node(head), self.is_closed(head)) {
                if !done.contains_key(&head) {
                    let new = [a, b].map(|t| self.rebuilt(t, &var, &done));
                    if let [Some(a), Some(b)] = new {
                        let new = call(self, f, a, b);
                        done.insert(head, new);
                    } else {
                        todo.push(next);
                        next = if new[0].is_none() { a } else { b };
                        continue;
                    }
                }
            }
            match todo.pop() {
                Some(outer) => next = outer,
                None => break,
            }
        }
        self.rebuilt(t, &var, &done).expect("the whole term is done last")
    }

    /// What `t` becomes in `rebuild`, unless it has a call that isn't done yet.
    fn rebuilt(
        &mut self,
        t: Id,
        var: &impl Fn(u32) -> Option<Id>,
        done: &HashMap<Id, Id>,
    ) -> Option<Id> {
        if self.is_closed(t) {
            return Some(t);
        }
        let head = self.skip_bits(t);
        let new = match self.node(head) {
            Node::Var(x) => var(x).unwrap_or(head),
            _ => *done.get(&head)?,
        };
        Some(self.copy_bits(t, new))
    }

    /// Matches pattern `p` against `t`, returning the bindings under which
    /// `p` is identical to `t`.
    pub fn pattern_match(&self, p: Id, t: Id) -> Option<Subst> {
        let (mut bindings, mut seen) = (Subst::default(), HashSet::default());
        let mut todo = vec![(p, t)];
        while let Some((p, t)) = todo.pop() {
            if self.is_closed(p) {
                if p != t {
                    return None;
                }
                continue;
            }
            match (self.node(p), self.node(t)) {
                (Node::Var(x), _) => {
                    if *bindings.entry(x).or_insert(t) != t {
                        return None;
                    }
                }
                (Node::Bit(b, p), Node::Bit(c, t)) if b == c => todo.push((p, t)),
                (Node::Call(f, pa, pb), Node::Call(g, ta, tb)) if f == g => {
                    if seen.insert((p, t)) {
                        todo.extend([(pb, tb), (pa, ta)]);
                    }
                }
                _ => return None,
            }
        }
        Some(bindings)
    }
}
