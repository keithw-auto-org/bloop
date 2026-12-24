//! The checker's terms, hash-consed, and the purely syntactic operations on
//! them: parts, substitution, and matching.
//!
//! Every distinct node is stored once, in a table that lives for a whole
//! check. So a term is the index of its node, two terms are identical
//! exactly when their indices are equal, and identical subterms are shared.
//! A term can be exponentially larger as a tree than in the table, so every
//! operation here visits a shared subterm once.

use crate::hash::{HashMap, HashSet};
use crate::term::{Step, Tail, Term};


/// A term: the index of its node in the store.
pub type Id = u32;

/// A substitution: the variables it binds, and to what.
pub type Subst = HashMap<u32, Id>;

/// A term node, whose children are the indices of other nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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

/// A node, and facts about the term it is the root of.
#[derive(Clone)]
struct Entry {
    node: Node,
    /// The term has no variables.
    closed: bool,
    /// Every function in the term is numbered below this.
    fns: u64,
}

#[derive(Clone, Default)]
pub struct Store {
    entries: Vec<Entry>,
    index: HashMap<Node, Id>,
}

impl Store {
    /// The index of `node`, adding it if it is new.
    fn intern(&mut self, node: Node) -> Id {
        if let Some(&id) = self.index.get(&node) {
            return id;
        }
        let (closed, fns) = match node {
            Node::E => (true, 0),
            Node::Var(_) => (false, 0),
            Node::Bit(_, t) => (self.is_closed(t), self.fns(t)),
            Node::Call(f, a, b) => (
                self.is_closed(a) && self.is_closed(b),
                (u64::from(f) + 1).max(self.fns(a)).max(self.fns(b)),
            ),
        };
        let id = Id::try_from(self.entries.len()).expect("fewer than 2^32 distinct terms");
        self.entries.push(Entry { node, closed, fns });
        self.index.insert(node, id);
        id
    }

    pub fn e(&mut self) -> Id {
        self.intern(Node::E)
    }

    pub fn var(&mut self, x: u32) -> Id {
        self.intern(Node::Var(x))
    }

    pub fn bit(&mut self, b: bool, t: Id) -> Id {
        self.intern(Node::Bit(b, t))
    }

    pub fn call(&mut self, f: u32, a: Id, b: Id) -> Id {
        self.intern(Node::Call(f, a, b))
    }

    /// `bits`, first to last, followed by `t`.
    pub fn bits(&mut self, bits: &[bool], t: Id) -> Id {
        bits.iter().rev().fold(t, |t, &b| self.bit(b, t))
    }

    /// Adds a term.
    pub fn add(&mut self, t: &Term) -> Id {
        let tail = match &t.tail {
            Tail::E => self.e(),
            Tail::Var(x) => self.var(*x),
            Tail::Call(f, a, b) => {
                let (a, b) = (self.add(a), self.add(b));
                self.call(*f, a, b)
            }
        };
        self.bits(&t.bits, tail)
    }

    pub fn node(&self, t: Id) -> Node {
        self.entries[t as usize].node
    }

    /// Whether `t` has no variables.
    pub fn is_closed(&self, t: Id) -> bool {
        self.entries[t as usize].closed
    }

    /// Every function in `t` is numbered below this.
    pub fn fns(&self, t: Id) -> u64 {
        self.entries[t as usize].fns
    }

    /// Whether `t` has no variables or calls: just bits, then `e`.
    pub fn is_literal(&self, t: Id) -> bool {
        self.is_closed(t) && self.fns(t) == 0
    }

    /// How many distinct terms there are.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Drops every term that is not part of one of `roots`, and renumbers
    /// the rest. Returns each old term's new index, if it was kept.
    pub fn collect(&mut self, roots: impl IntoIterator<Item = Id>) -> Vec<Option<Id>> {
        let mut keep = vec![false; self.len()];
        roots.into_iter().for_each(|t| keep[t as usize] = true);
        // A term's parts are always added before it. So going down from the
        // newest term reaches each one after every term it is part of...
        for t in (0..self.len()).rev() {
            match self.entries[t].node {
                Node::Bit(_, a) if keep[t] => keep[a as usize] = true,
                Node::Call(_, a, b) if keep[t] => {
                    keep[a as usize] = true;
                    keep[b as usize] = true;
                }
                _ => {}
            }
        }
        // ...and going back up reaches each one after its parts.
        let old = std::mem::take(self);
        let mut moved = vec![None; keep.len()];
        for (t, entry) in old.entries.into_iter().enumerate().filter(|(t, _)| keep[*t]) {
            let part = |a: Id| moved[a as usize].expect("a kept term's parts are kept");
            moved[t] = Some(self.intern(match entry.node {
                Node::Bit(b, a) => Node::Bit(b, part(a)),
                Node::Call(f, a, b) => Node::Call(f, part(a), part(b)),
                node => node,
            }));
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

    /// The part of `t` that `path` picks, if it exists.
    pub fn at(&self, t: Id, path: &[Step]) -> Option<Id> {
        path.iter().try_fold(t, |t, step| match (step, self.node(t)) {
            (Step::S, Node::Bit(_, part))
            | (Step::A, Node::Call(_, part, _))
            | (Step::B, Node::Call(_, _, part)) => Some(part),
            _ => None,
        })
    }

    /// `t` with the part at `path` replaced by `new`, if that part exists.
    pub fn replace_at(&mut self, t: Id, path: &[Step], new: Id) -> Option<Id> {
        // Walk down to the part, then rebuild each node on the way back up.
        let mut above = Vec::with_capacity(path.len());
        let mut part = t;
        for step in path {
            above.push(self.node(part));
            part = self.at(part, &[*step])?;
        }
        let nodes = above.into_iter().zip(path).rev();
        Some(nodes.fold(new, |new, (node, step)| match (node, step) {
            (Node::Bit(b, _), _) => self.bit(b, new),
            (Node::Call(f, _, b), Step::A) => self.call(f, new, b),
            (Node::Call(f, a, _), _) => self.call(f, a, new),
            _ => unreachable!("the path exists"),
        }))
    }

    /// Applies `s` to `t`, replacing all bound variables simultaneously.
    /// Variables it doesn't bind map to themselves.
    pub fn subst(&mut self, t: Id, s: &Subst) -> Id {
        self.subst_shared(t, s, &mut HashMap::default())
    }

    /// `subst`, where `done` holds the results for the calls seen so far.
    fn subst_shared(&mut self, t: Id, s: &Subst, done: &mut HashMap<Id, Id>) -> Id {
        if self.is_closed(t) {
            return t;
        }
        let (bits, tail) = self.split_bits(t);
        let new = match self.node(tail) {
            Node::Var(x) => s.get(&x).copied().unwrap_or(tail),
            Node::Call(f, a, b) => match done.get(&tail) {
                Some(&new) => new,
                None => {
                    let (a, b) = (self.subst_shared(a, s, done), self.subst_shared(b, s, done));
                    let new = self.call(f, a, b);
                    done.insert(tail, new);
                    new
                }
            },
            Node::E | Node::Bit(..) => unreachable!("a term with variables, after its bits"),
        };
        self.bits(&bits, new)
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
