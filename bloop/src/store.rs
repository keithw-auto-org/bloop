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
//! operation on arbitrary terms visits a shared call once. The bounded scan
//! for leaps explicitly counts occurrences instead.

use crate::hash::{HashMap, HashSet, Index};
use crate::term::{Atom, Head, Step, Tail, Term};
use std::borrow::Borrow;

/// A term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Id {
    /// Up to 63 leading bits: the first is the lowest bit of the word, and
    /// a 1 follows the last, so no bits is the word 1.
    bits: u64,
    /// The index of the entry for what follows them.
    entry: u32,
}

/// The top bit of a word.
const TOP: u64 = 1 << 63;

/// A substitution: the variables it binds, and to what.
pub type Subst = HashMap<u32, Id>;

/// The shape of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

/// A term with one hole. Save only what is needed to fill it, outermost first.
pub struct Context(Vec<Parent>);

enum Parent {
    Bits(u64, u32),
    First(u32, Id),  // fN _ b
    Second(u32, Id), // fN a _
}

impl Context {
    pub fn fill(self, store: &mut Store, part: Id) -> Id {
        self.0.into_iter().rev().fold(part, |t, parent| match parent {
            Parent::Bits(bits, n) => store.put_front(bits, n, t),
            Parent::First(f, b) => store.call(f, t, b),
            Parent::Second(f, a) => store.call(f, a, t),
        })
    }
}

/// What the table holds: a term with no leading bits, or a block.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Shape {
    E,
    Var(u32),
    Call(u32, Id, Id),
    /// 64 bits, the first lowest, followed by the entry with this index.
    Block(u64, u32),
}

/// A shape, and facts about the term it is the root of.
#[derive(Clone)]
struct Entry {
    shape: Shape,
    /// The term has no variables.
    closed: bool,
    /// Every function in the term is numbered below this.
    fns: u64,
}

impl Borrow<Shape> for Entry {
    fn borrow(&self) -> &Shape {
        &self.shape
    }
}

#[derive(Clone, Default)]
pub struct Store {
    entries: Vec<Entry>,
    index: Index,
}

/// Where a collection moved each entry, if it kept it.
pub struct Moved(Vec<Option<u32>>);

impl Moved {
    /// Where a term is now, if it was kept.
    pub fn get(&self, t: Id) -> Option<Id> {
        self.0[t.entry as usize].map(|entry| Id { entry, ..t })
    }
}

impl Store {
    /// The index of the entry for `shape`, adding it if it is new.
    fn intern(&mut self, shape: Shape) -> u32 {
        if let Some(entry) = self.index.find_or_add(&shape, &self.entries) {
            return entry;
        }
        let part = |i: u32| &self.entries[i as usize];
        let (closed, fns) = match shape {
            Shape::E => (true, 0),
            Shape::Var(_) => (false, 0),
            Shape::Block(_, rest) => (part(rest).closed, part(rest).fns),
            Shape::Call(f, a, b) => {
                let (a, b) = (part(a.entry), part(b.entry));
                (a.closed && b.closed, (u64::from(f) + 1).max(a.fns).max(b.fns))
            }
        };
        self.entries.push(Entry { shape, closed, fns });
        self.entries.len() as u32 - 1
    }

    /// The term for `shape`, with no bits in front of it.
    fn whole(&mut self, shape: Shape) -> Id {
        Id { bits: 1, entry: self.intern(shape) }
    }

    pub fn e(&mut self) -> Id {
        self.whole(Shape::E)
    }

    pub fn var(&mut self, x: u32) -> Id {
        self.whole(Shape::Var(x))
    }

    pub fn bit(&mut self, b: bool, t: Id) -> Id {
        let bits = t.bits << 1 | u64::from(b);
        if t.bits & TOP == 0 {
            return Id { bits, ..t };
        }
        // That makes 64 bits, and pushed the 1 that ends them off the top.
        self.whole(Shape::Block(bits, t.entry))
    }

    pub fn call(&mut self, f: u32, a: Id, b: Id) -> Id {
        self.whole(Shape::Call(f, a, b))
    }

    /// `bits`, first to last, followed by `t`.
    pub fn bits(&mut self, bits: &[bool], t: Id) -> Id {
        bits.rchunks(64).fold(t, |end, chunk| {
            let word = chunk.iter().rev().fold(0, |w, &b| (w << 1) | u64::from(b));
            self.put_front(word, chunk.len() as u32, end)
        })
    }

    /// Adds a term.
    pub fn add(&mut self, t: &Term) -> Id {
        // Calls whose arguments aren't all added yet, each with its second
        // argument, or once the first is added, with that.
        enum Missing<'a> {
            Both(&'a Term, &'a Term),
            Second(&'a Term, Id),
        }
        let mut calls = Vec::new();
        let mut next = t;
        loop {
            let tail = match &next.tail {
                Tail::E => self.e(),
                Tail::Var(x) => self.var(*x),
                // Two literal arguments need no traversal stack.
                Tail::Call(f, a, b) if matches!(a.tail, Tail::E) && matches!(b.tail, Tail::E) => {
                    let e = self.e();
                    let a = self.bits(&a.bits, e);
                    let b = self.bits(&b.bits, e);
                    self.call(*f, a, b)
                }
                Tail::Call(_, a, b) => {
                    calls.push(Missing::Both(next, b));
                    next = a;
                    continue;
                }
            };
            // This ends a term, and every call that it is the last part of.
            let mut id = self.bits(&next.bits, tail);
            loop {
                match calls.pop() {
                    None => return id,
                    Some(Missing::Both(call, b)) => {
                        calls.push(Missing::Second(call, id));
                        next = b;
                        break;
                    }
                    Some(Missing::Second(call, a)) => {
                        let Tail::Call(f, ..) = call.tail else { unreachable!("it is a call") };
                        let whole = self.call(f, a, id);
                        id = self.bits(&call.bits, whole);
                    }
                }
            }
        }
    }

    /// A term written out as syntax, undoing `add`.
    pub fn term(&self, t: Id) -> Term {
        let mut todo = vec![t];
        let atom = || {
            let (bits, tail) = self.split_bits(todo.pop().expect("a missing argument"));
            let head = match self.node(tail) {
                Node::Var(x) => Head::Var(x),
                Node::Call(f, a, b) => {
                    todo.extend([b, a]);
                    Head::Call(f)
                }
                Node::E | Node::Bit(..) => Head::E,
            };
            Ok::<_, std::convert::Infallible>(Atom { bits, head })
        };
        let Ok(term) = Term::read(atom);
        term
    }

    pub fn node(&self, t: Id) -> Node {
        if t.bits != 1 {
            return Node::Bit(t.bits & 1 == 1, Id { bits: t.bits >> 1, ..t });
        }
        match self.entries[t.entry as usize].shape {
            Shape::E => Node::E,
            Shape::Var(x) => Node::Var(x),
            Shape::Call(f, a, b) => Node::Call(f, a, b),
            Shape::Block(bits, entry) => {
                Node::Bit(bits & 1 == 1, Id { bits: bits >> 1 | TOP, entry })
            }
        }
    }

    /// Whether `t` has no variables.
    pub fn is_closed(&self, t: Id) -> bool {
        self.entries[t.entry as usize].closed
    }

    /// Every function in `t` is numbered below this.
    pub fn fns(&self, t: Id) -> u64 {
        self.entries[t.entry as usize].fns
    }

    /// Whether `t` has no variables or calls: just bits, then `e`.
    pub fn is_literal(&self, t: Id) -> bool {
        self.is_closed(t) && self.fns(t) == 0
    }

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
        self.index.clear();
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

    /// Splits `t` into its leading bits and what follows them.
    pub fn split_bits(&self, mut t: Id) -> (Vec<bool>, Id) {
        let mut bits = Vec::new();
        while let Node::Bit(b, rest) = self.node(t) {
            bits.push(b);
            t = rest;
        }
        (bits, t)
    }

    /// The leading bits of `t`, and then `end`. Takes a step for each 64 bits.
    pub fn copy_bits(&mut self, t: Id, mut end: Id) -> Id {
        let mut blocks = Vec::new();
        let mut entry = t.entry;
        while let Shape::Block(block, rest) = self.entries[entry as usize].shape {
            blocks.push(block);
            entry = rest;
        }
        for block in blocks.into_iter().rev() {
            end = self.put_front(block, 64, end);
        }
        let n = 63 - t.bits.leading_zeros();
        self.put_front(t.bits ^ 1 << n, n, end)
    }

    /// `n` bits, the first lowest, and then `end`, for n up to 64.
    fn put_front(&mut self, bits: u64, n: u32, end: Id) -> Id {
        let inline = 63 - end.bits.leading_zeros();
        let both = u128::from(bits) | u128::from(end.bits ^ 1 << inline) << n;
        let more = n + inline;
        if more < 64 {
            return Id { bits: both as u64 | 1 << more, ..end };
        }
        // The last 64 become a block.
        let first = more - 64;
        let block = Shape::Block((both >> first) as u64, end.entry);
        Id { bits: both as u64 & ((1 << first) - 1) | 1 << first, entry: self.intern(block) }
    }

    /// `t` without its leading bits.
    pub fn skip_bits(&self, t: Id) -> Id {
        let mut entry = t.entry;
        while let Shape::Block(_, rest) = self.entries[entry as usize].shape {
            entry = rest;
        }
        Id { bits: 1, entry }
    }

    /// Function numbers in tree order, including repeated occurrences of
    /// shared calls. Use only on source syntax or with a bound on the scan.
    pub fn calls(&self, t: Id) -> impl Iterator<Item = u32> + '_ {
        let mut todo = vec![t];
        std::iter::from_fn(move || {
            while let Some(t) = todo.pop() {
                if let Node::Call(f, a, b) = self.node(self.skip_bits(t)) {
                    todo.extend([b, a]);
                    return Some(f);
                }
            }
            None
        })
    }

    /// Splits off the first `n` leading bits of `t`, if it has that many, for
    /// n up to 32: gives them followed by the variable `x`, and the rest.
    pub fn split_at(&self, t: Id, n: u32, x: Id) -> Option<(Id, Id)> {
        let (bits, rest) = self.take_bits(t, n)?;
        Some((Id { bits: bits | 1 << n, ..x }, rest))
    }

    /// Take up to 32 bits, crossing at most one block boundary.
    #[inline]
    fn take_bits(&self, t: Id, n: u32) -> Option<(u64, Id)> {
        debug_assert!(n <= 32);
        let inline = 63 - t.bits.leading_zeros();
        let (head, rest) = if n <= inline {
            (t.bits, Id { bits: t.bits >> n, ..t })
        } else {
            let Shape::Block(block, entry) = self.entries[t.entry as usize].shape else {
                return None;
            };
            let head = (t.bits ^ 1 << inline) | block << inline;
            let more = n - inline;
            (head, Id { bits: block >> more | 1 << (64 - more), entry })
        };
        Some((head & ((1 << n) - 1), rest))
    }

    /// Follow the path once, keeping the parents needed to rebuild the term.
    pub fn focus(&self, mut t: Id, mut path: &[Step]) -> Option<(Id, Context)> {
        let mut parents = Vec::with_capacity(path.len());
        while let Some((&step, rest)) = path.split_first() {
            path = rest;
            if step == Step::S {
                // Record a run of suffix steps in one word. The replacement
                // can have a different alignment when we put them back.
                let more = rest.iter().take(31).take_while(|&&s| s == Step::S).count();
                let n = 1 + more as u32;
                let (bits, part) = self.take_bits(t, n)?;
                parents.push(Parent::Bits(bits, n));
                t = part;
                path = &rest[more..];
                continue;
            }
            let Node::Call(f, a, b) = self.node(t) else { return None };
            if step == Step::A {
                parents.push(Parent::First(f, b));
                t = a;
            } else {
                parents.push(Parent::Second(f, a));
                t = b;
            }
        }
        Some((t, Context(parents)))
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
        Some(if t == head { new } else { self.copy_bits(t, new) })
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
