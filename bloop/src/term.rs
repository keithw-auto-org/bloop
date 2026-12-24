//! Terms as syntax, the way programs write them. The checker works on the
//! same terms hash-consed, in a `Store`.

/// A term: its leading bits, first to last, then what follows them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub bits: Vec<bool>,
    pub tail: Tail,
}

/// What follows a term's leading bits.
#[derive(Clone, Debug, PartialEq, Eq)]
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
    pub fn after(self, bits: impl IntoIterator<Item = bool>) -> Term {
        let bits = bits.into_iter().chain(self.bits).collect();
        Term { bits, tail: self.tail }
    }
}
