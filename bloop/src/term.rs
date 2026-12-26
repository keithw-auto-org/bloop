//! Terms as syntax, the way programs write them. The checker works on the
//! same terms hash-consed, in a `Store`.
//!
//! A program can nest calls as deeply as it likes, so nothing that the checker
//! does with a term recurses on its nesting.

/// A term: its leading bits, first to last, then what follows them.
#[derive(Clone, Debug, Eq)]
pub struct Term {
    pub bits: Vec<bool>,
    pub tail: Tail,
}

/// What follows a term's leading bits.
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    S,
    A,
    B,
}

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

    /// Reads a term in Polish notation: its first atom, then, for a call, the
    /// two arguments. `next` gives each atom in turn.
    pub fn read<E>(mut next: impl FnMut() -> Result<Atom, E>) -> Result<Term, E> {
        // Calls whose arguments aren't all read yet, each with its leading
        // bits, and its first argument once that is.
        let mut calls: Vec<(Vec<bool>, u32, Option<Box<Term>>)> = Vec::new();
        loop {
            let Atom { bits, head } = next()?;
            let tail = match head {
                Head::E => Tail::E,
                Head::Var(x) => Tail::Var(x),
                Head::Call(f) => {
                    calls.push((bits, f, None));
                    continue;
                }
            };
            // This ends a term, and every call that it is the last part of.
            let mut term = Term { bits, tail };
            loop {
                match calls.pop() {
                    None => return Ok(term),
                    Some((bits, f, None)) => {
                        calls.push((bits, f, Some(Box::new(term))));
                        break;
                    }
                    Some((bits, f, Some(a))) => {
                        term = Term { bits, tail: Tail::Call(f, a, Box::new(term)) };
                    }
                }
            }
        }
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

/// An atom of a term in Polish notation: leading bits, then a head.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub bits: Vec<bool>,
    pub head: Head,
}

/// What follows an atom's leading bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Head {
    /// The empty string.
    E,
    /// The variable `vN`.
    Var(u32),
    /// The function `fN`, whose arguments follow.
    Call(u32),
}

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
