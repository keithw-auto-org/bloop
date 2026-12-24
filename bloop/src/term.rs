//! Terms and the purely syntactic operations on them: parts, substitution, and matching.
//!
//! Every term is some leading bits followed by a tail: `e`, a variable, or a
//! call. The leading bits are stored packed, in `Bits`.

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

/// A string of bits, stored packed.
///
/// A string is stored reversed, last bit first, so its first bit is the last
/// one stored. Up to 64 bits fit in a word, stored inline. A longer string
/// lives in a shared buffer, with a length: taking the suffix shortens the
/// length, and putting a bit in front pushes onto the buffer, copying it
/// first only if a longer string already extends it. So the first bit, the
/// suffix, and putting a bit in front are all O(1), the last amortized, and
/// short strings never allocate.
#[derive(Clone)]
pub struct Bits(Repr);

#[derive(Clone)]
enum Repr {
    /// `len` ≤ 64 bits, reversed, with every bit from `len` up zero.
    Small { word: u64, len: u8 },
    /// `len` > 64 bits, reversed, in the first `len` bits of a buffer.
    Large { buf: Rc<RefCell<Buffer>>, len: usize },
}

/// Reversed bits, packed into words, of which the first `used` are in use.
struct Buffer {
    words: Vec<u64>,
    used: usize,
}

impl Buffer {
    fn get(&self, i: usize) -> bool {
        self.words[i / 64] >> (i % 64) & 1 == 1
    }

    fn push(&mut self, b: bool) {
        let (word, bit) = (self.used / 64, self.used % 64);
        if word == self.words.len() {
            self.words.push(0);
        }
        self.words[word] = self.words[word] & !(1 << bit) | u64::from(b) << bit;
        self.used += 1;
    }
}

/// The low `n` bits set, for `n` ≤ 64.
fn mask(n: usize) -> u64 {
    if n == 64 { u64::MAX } else { (1 << n) - 1 }
}

impl Default for Bits {
    fn default() -> Bits {
        Bits(Repr::Small { word: 0, len: 0 })
    }
}

impl Bits {
    pub fn len(&self) -> usize {
        match &self.0 {
            Repr::Small { len, .. } => usize::from(*len),
            Repr::Large { len, .. } => *len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The bit at position `i`, counting from the front.
    pub fn get(&self, i: usize) -> bool {
        let len = self.len();
        assert!(i < len);
        let j = len - 1 - i;
        match &self.0 {
            Repr::Small { word, .. } => word >> j & 1 == 1,
            Repr::Large { buf, .. } => buf.borrow().get(j),
        }
    }

    /// The bits from front to back.
    pub fn iter(&self) -> impl Iterator<Item = bool> + '_ {
        (0..self.len()).map(|i| self.get(i))
    }

    /// The string without its first bit.
    pub fn suffix(&self) -> Bits {
        self.drop(1)
    }

    /// The string without its first `n` bits.
    pub fn drop(&self, n: usize) -> Bits {
        let len = self.len() - n;
        match &self.0 {
            Repr::Small { word, .. } => Bits(Repr::Small {
                word: word & mask(len),
                len: len as u8,
            }),
            Repr::Large { buf, .. } if len <= 64 => Bits(Repr::Small {
                word: buf.borrow().words[0] & mask(len),
                len: len as u8,
            }),
            Repr::Large { buf, .. } => Bits(Repr::Large {
                buf: buf.clone(),
                len,
            }),
        }
    }

    /// `b` followed by this string.
    pub fn push_front(&self, b: bool) -> Bits {
        match &self.0 {
            Repr::Small { word, len } if *len < 64 => Bits(Repr::Small {
                word: word | u64::from(b) << len,
                len: len + 1,
            }),
            Repr::Small { word, .. } => {
                let mut buffer = Buffer {
                    words: vec![*word],
                    used: 64,
                };
                buffer.push(b);
                Bits(Repr::Large {
                    buf: Rc::new(RefCell::new(buffer)),
                    len: 65,
                })
            }
            Repr::Large { buf, len } => {
                let mut buffer = buf.borrow_mut();
                if buffer.used == *len {
                    buffer.push(b);
                    return Bits(Repr::Large {
                        buf: buf.clone(),
                        len: len + 1,
                    });
                }
                // A longer string extends this buffer, so copy our bits first.
                let mut copy = Buffer {
                    words: buffer.words[..len.div_ceil(64)].to_vec(),
                    used: *len,
                };
                copy.push(b);
                Bits(Repr::Large {
                    buf: Rc::new(RefCell::new(copy)),
                    len: len + 1,
                })
            }
        }
    }

    /// This string followed by `rest`.
    pub fn concat(&self, rest: &Bits) -> Bits {
        (0..self.len()).rev().fold(rest.clone(), |t, i| t.push_front(self.get(i)))
    }

    /// Whether this string starts with `prefix`.
    pub fn starts_with(&self, prefix: &Bits) -> bool {
        prefix.len() <= self.len() && (0..prefix.len()).all(|i| self.get(i) == prefix.get(i))
    }
}

impl FromIterator<bool> for Bits {
    /// Bits from front to back.
    fn from_iter<I: IntoIterator<Item = bool>>(bits: I) -> Bits {
        let bits: Vec<bool> = bits.into_iter().collect();
        bits.iter().rev().fold(Bits::default(), |t, &b| t.push_front(b))
    }
}

impl PartialEq for Bits {
    fn eq(&self, other: &Bits) -> bool {
        match (&self.0, &other.0) {
            (Repr::Small { word: a, len: m }, Repr::Small { word: b, len: n }) => a == b && m == n,
            (Repr::Large { buf: a, len: m }, Repr::Large { buf: b, len: n }) => {
                // Both are stored from bit 0 of their buffers, so compare words.
                let (a, b, len) = (a.borrow(), b.borrow(), *m);
                let (full, rest) = (len / 64, len % 64);
                m == n
                    && a.words[..full] == b.words[..full]
                    && (rest == 0 || (a.words[full] ^ b.words[full]) & mask(rest) == 0)
            }
            // Small strings have at most 64 bits, and large ones more.
            _ => false,
        }
    }
}

impl Eq for Bits {}

impl fmt::Debug for Bits {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.iter().try_for_each(|b| f.write_str(if b { "1" } else { "0" }))
    }
}

/// A term: leading bits, then a tail. Cheap to clone; parts are shared and never modified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub bits: Bits,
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
    Call(u32, Rc<Term>, Rc<Term>),
}

/// A path letter: the suffix of a term with leading bits, or a call's first or second argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    S,
    A,
    B,
}

/// A substitution as a list of bindings. Variables it doesn't bind map to themselves.
pub type Subst = [(u32, Term)];

impl Term {
    fn of(tail: Tail) -> Term {
        Term {
            bits: Bits::default(),
            tail,
        }
    }

    pub fn e() -> Term {
        Term::of(Tail::E)
    }

    pub fn var(x: u32) -> Term {
        Term::of(Tail::Var(x))
    }

    pub fn call(f: u32, a: Term, b: Term) -> Term {
        Term::of(Tail::Call(f, Rc::new(a), Rc::new(b)))
    }

    /// The literal for some bits: the bits, then `e`.
    pub fn literal(bits: Bits) -> Term {
        Term { bits, tail: Tail::E }
    }

    /// `b` followed by this term.
    pub fn push_front(&self, b: bool) -> Term {
        Term {
            bits: self.bits.push_front(b),
            tail: self.tail.clone(),
        }
    }

    /// `bits` followed by this term.
    pub fn after(&self, bits: &Bits) -> Term {
        Term {
            bits: bits.concat(&self.bits),
            tail: self.tail.clone(),
        }
    }

    /// The suffix of a term with leading bits.
    fn suffix(&self) -> Option<Term> {
        (!self.bits.is_empty()).then(|| Term {
            bits: self.bits.suffix(),
            tail: self.tail.clone(),
        })
    }

    /// Whether `ok` holds of this term and of every part inside it, where
    /// the parts are the arguments of calls.
    pub fn all(&self, ok: &impl Fn(&Term) -> bool) -> bool {
        ok(self)
            && match &self.tail {
                Tail::Call(_, a, b) => a.all(ok) && b.all(ok),
                Tail::E | Tail::Var(_) => true,
            }
    }

    /// Whether this is exactly the variable `vN`, with no leading bits.
    pub fn is_var(&self, n: u32) -> bool {
        self.bits.is_empty() && self.tail == Tail::Var(n)
    }
}

/// The part of `t` that `path` picks, if it exists.
pub fn at(t: &Term, path: &[Step]) -> Option<Term> {
    path.iter().try_fold(t.clone(), |t, step| match (step, &t.tail) {
        (Step::S, _) => t.suffix(),
        (Step::A, Tail::Call(_, a, _)) if t.bits.is_empty() => Some((**a).clone()),
        (Step::B, Tail::Call(_, _, b)) if t.bits.is_empty() => Some((**b).clone()),
        _ => None,
    })
}

/// `t` with the part at `path` replaced by `new`, if that part exists.
pub fn replace_at(t: &Term, path: &[Step], new: Term) -> Option<Term> {
    let Some((step, rest)) = path.split_first() else {
        return Some(new);
    };
    match (step, &t.tail) {
        (Step::S, _) => Some(replace_at(&t.suffix()?, rest, new)?.push_front(t.bits.get(0))),
        (Step::A, Tail::Call(f, a, b)) if t.bits.is_empty() => {
            Some(Term::call(*f, replace_at(a, rest, new)?, (**b).clone()))
        }
        (Step::B, Tail::Call(f, a, b)) if t.bits.is_empty() => {
            Some(Term::call(*f, (**a).clone(), replace_at(b, rest, new)?))
        }
        _ => None,
    }
}

/// Applies `s` to `t`, replacing all bound variables simultaneously.
pub fn subst(t: &Term, s: &Subst) -> Term {
    let tail = match &t.tail {
        Tail::Var(x) => match s.iter().find(|(y, _)| y == x) {
            Some((_, u)) => u.clone(),
            None => return t.clone(),
        },
        Tail::Call(f, a, b) => Term::call(*f, subst(a, s), subst(b, s)),
        Tail::E => return t.clone(),
    };
    tail.after(&t.bits)
}

/// Matches pattern `p` against `t` in one left-to-right walk, returning the
/// bindings under which `p` is identical to `t`.
pub fn pattern_match(p: &Term, t: &Term) -> Option<Vec<(u32, Term)>> {
    fn walk(p: &Term, t: &Term, bindings: &mut Vec<(u32, Term)>) -> bool {
        // The pattern's leading bits must begin the term's; then match what follows.
        if !t.bits.starts_with(&p.bits) {
            return false;
        }
        let rest = Term {
            bits: t.bits.drop(p.bits.len()),
            tail: t.tail.clone(),
        };
        match (&p.tail, &rest.tail) {
            (Tail::Var(x), _) => match bindings.iter().find(|(y, _)| y == x) {
                Some((_, bound)) => *bound == rest,
                None => {
                    bindings.push((*x, rest));
                    true
                }
            },
            (Tail::E, Tail::E) => rest.bits.is_empty(),
            (Tail::Call(f, pa, pb), Tail::Call(g, ta, tb)) => {
                rest.bits.is_empty() && f == g && walk(pa, ta, bindings) && walk(pb, tb, bindings)
            }
            _ => false,
        }
    }
    let mut bindings = Vec::new();
    walk(p, t, &mut bindings).then_some(bindings)
}
