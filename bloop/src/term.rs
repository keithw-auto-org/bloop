//! Terms as syntax, the way programs write them. The checker works on the
//! same terms hash-consed, in a `Store`.
//!
//! A program can nest calls as deeply as it likes, so nothing that the checker
//! does with a term recurses on its nesting.

#[cfg(verus_only)]
use crate::proof;
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// A term: its leading bits, first to last, then what follows them.
#[verifier::external_derive]
#[derive(Clone, Debug, Eq)]
pub struct Term {
    pub bits: Vec<bool>,
    pub tail: Tail,
}

/// What follows a term's leading bits.
#[verifier::external_derive]
#[derive(Clone, Debug, Eq)]
pub enum Tail {
    /// The empty string.
    E,
    /// The variable `vN`.
    Var(u32),
    /// The call `fN s t`.
    Call(u32, Box<Term>, Box<Term>),
}

/// A path letter: the suffix of a term with leading bits, or a call's first or second argument.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    S,
    A,
    B,
}

} // verus!

impl Term {
    pub const fn e() -> Term {
        Term::literal(Vec::new())
    }

    /// The literal for some bits: the bits, then `e`.
    pub const fn literal(bits: Vec<bool>) -> Term {
        Term { bits, tail: Tail::E }
    }

    pub const fn var(x: u32) -> Term {
        Term { bits: Vec::new(), tail: Tail::Var(x) }
    }

    pub fn call(f: u32, a: Term, b: Term) -> Term {
        Term { bits: Vec::new(), tail: Tail::Call(f, Box::new(a), Box::new(b)) }
    }

    /// `bits`, then this term.
    pub fn after(mut self, bits: impl IntoIterator<Item = bool>) -> Term {
        self.bits = bits.into_iter().chain(std::mem::take(&mut self.bits)).collect();
        self
    }

    /// The first atom.
    fn first(&self) -> (&[bool], Head) {
        let head = match self.tail {
            Tail::E => Head::E,
            Tail::Var(x) => Head::Var(x),
            Tail::Call(f, ..) => Head::Call(f),
        };
        (&self.bits, head)
    }

    /// This term and all its calls' arguments, in Polish notation's order: each
    /// one's first atom is the next atom of the whole.
    pub fn atoms(&self) -> impl Iterator<Item = &Term> {
        let mut todo = vec![self];
        std::iter::from_fn(move || {
            let term = todo.pop()?;
            if let Tail::Call(_, a, b) = &term.tail {
                todo.extend([&**b, &**a]);
            }
            Some(term)
        })
    }
}

verus! {

/// An atom of a term in Polish notation: leading bits, then a head.
#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub bits: Vec<bool>,
    pub head: Head,
}

/// What follows an atom's leading bits.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Head {
    /// The empty string.
    E,
    /// The variable `vN`.
    Var(u32),
    /// The function `fN`, whose arguments follow.
    Call(u32),
}

} // verus!

verus! {

/// Puts a term together from its atoms, which come in Polish notation's order.
pub struct Builder {
    /// Calls whose arguments aren't all there yet, each with its leading bits,
    /// and its first argument once that is.
    calls: Vec<(Vec<bool>, u32, Option<Box<Term>>)>,
}

impl Builder {
    /// The bits of the atoms so far.
    pub closed spec fn so_far(self) -> Seq<bool> {
        proof::encode_calls(self.calls@)
    }

    /// If a term, and then some bits, are the atoms so far and then `rest`,
    /// then `rest` starts with a term too.
    pub proof fn needs_a_term(
        self, t: crate::language::Term, after: Seq<bool>, rest: Seq<bool>,
    ) -> (r: (crate::language::Term, Seq<bool>))
        requires crate::language::encode_term(t) + after == self.so_far() + rest,
        ensures rest == crate::language::encode_term(r.0) + r.1,
    {
        proof::calls_need_a_term(self.calls@, t, after, rest)
    }

    pub fn new() -> (builder: Builder)
        ensures builder.so_far() == Seq::<bool>::empty(),
    {
        Builder { calls: Vec::new() }
    }

    /// Adds the next atom, and gives the term if that was its last.
    pub fn add(&mut self, atom: Atom) -> (r: Option<Term>)
        ensures match r {
            Some(t) => crate::language::encode_term(proof::term(t))
                == old(self).so_far() + proof::encode_atom(atom.bits@, atom.head),
            None => final(self).so_far()
                == old(self).so_far() + proof::encode_atom(atom.bits@, atom.head),
        },
    {
        let ghost before = self.so_far();
        let ghost added = proof::encode_atom(atom.bits@, atom.head);
        let bits = atom.bits;
        let tail = match atom.head {
            Head::E => Tail::E,
            Head::Var(x) => Tail::Var(x),
            Head::Call(f) => {
                self.calls.push((bits, f, None));
                proof {
                    let call = (bits, f, None::<Box<Term>>);
                    proof::calls_push(old(self).calls@, call);
                    assert(proof::encode_call(call) =~= added);
                }
                return None;
            }
        };
        // This ends a term, and every call that it is the last part of.
        let mut term = Term { bits, tail };
        proof { proof::encode_with_bits(bits@, proof::tail(tail)); }
        loop
            invariant
                before == old(self).so_far(),
                added == proof::encode_atom(atom.bits@, atom.head),
                before + added == proof::encode_calls(self.calls@)
                    + crate::language::encode_term(proof::term(term)),
            decreases self.calls@.len(),
        {
            let ghost calls = self.calls@;
            match self.calls.pop() {
                None => {
                    proof { proof::no_calls(calls, proof::term(term)); }
                    return Some(term);
                }
                Some((bits, f, None)) => {
                    let ghost t = term;
                    self.calls.push((bits, f, Some(Box::new(term))));
                    proof {
                        proof::first_argument(calls, bits, f, t);
                        assert(self.calls@ =~= calls.drop_last().push((bits, f, Some(Box::new(t)))));
                    }
                    return None;
                }
                Some((bits, f, Some(a))) => {
                    let ghost t = term;
                    term = Term { bits, tail: Tail::Call(f, a, Box::new(term)) };
                    proof { proof::second_argument(calls, bits, f, *a, t); }
                }
            }
        }
    }
}

} // verus!

impl PartialEq for Term {
    /// Two terms are the same if their atoms are, in order.
    fn eq(&self, other: &Term) -> bool {
        self.atoms().map(Term::first).eq(other.atoms().map(Term::first))
    }
}

impl PartialEq for Tail {
    fn eq(&self, other: &Tail) -> bool {
        match (self, other) {
            (Tail::E, Tail::E) => true,
            (Tail::Var(x), Tail::Var(y)) => x == y,
            (Tail::Call(f, a, b), Tail::Call(g, c, d)) => f == g && a == c && b == d,
            _ => false,
        }
    }
}

impl Drop for Term {
    /// Frees deeply nested calls in a loop, where Rust would recurse.
    fn drop(&mut self) {
        let nested = |t: &Term| matches!(t.tail, Tail::Call(..));
        if !matches!(&self.tail, Tail::Call(_, a, b) if nested(a) || nested(b)) {
            return;
        }
        let mut todo = vec![std::mem::replace(&mut self.tail, Tail::E)];
        while let Some(tail) = todo.pop() {
            if let Tail::Call(_, mut a, mut b) = tail {
                todo.extend([&mut a, &mut b].map(|t| std::mem::replace(&mut t.tail, Tail::E)));
            }
        }
    }
}
