//! Terms and the purely syntactic operations on them: parts, substitution, and matching.

use std::rc::Rc;

/// A term. Parts are shared and never modified.
#[derive(Debug, PartialEq, Eq)]
pub enum Term {
    /// The empty string.
    E,
    /// A bit followed by a term. A literal like `0110` is a chain of these ending in `E`.
    Bit(bool, Rc<Term>),
    /// The variable `vN`.
    Var(u32),
    /// The call `fN s t`.
    Call(u32, Rc<Term>, Rc<Term>),
}

/// A path letter: the suffix of a bit term, or a call's first or second argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    S,
    A,
    B,
}

/// A substitution as a list of bindings. Variables it doesn't bind map to themselves.
pub type Subst = [(u32, Rc<Term>)];

pub fn e() -> Rc<Term> {
    Rc::new(Term::E)
}

pub fn bit(b: bool, t: Rc<Term>) -> Rc<Term> {
    Rc::new(Term::Bit(b, t))
}

pub fn var(x: u32) -> Rc<Term> {
    Rc::new(Term::Var(x))
}

pub fn call(f: u32, a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
    Rc::new(Term::Call(f, a, b))
}

impl Term {
    /// Whether `ok` holds of this term and of every part inside it.
    pub fn all(&self, ok: &impl Fn(&Term) -> bool) -> bool {
        ok(self)
            && match self {
                Term::Bit(_, t) => t.all(ok),
                Term::Call(_, a, b) => a.all(ok) && b.all(ok),
                Term::E | Term::Var(_) => true,
            }
    }
}

/// The part of `t` that `path` picks, if it exists.
pub fn at<'a>(t: &'a Rc<Term>, path: &[Step]) -> Option<&'a Rc<Term>> {
    path.iter().try_fold(t, |t, step| match (&**t, step) {
        (Term::Bit(_, s), Step::S)
        | (Term::Call(_, s, _), Step::A)
        | (Term::Call(_, _, s), Step::B) => Some(s),
        _ => None,
    })
}

/// `t` with the part at `path` replaced by `new`, if that part exists.
pub fn replace_at(t: &Rc<Term>, path: &[Step], new: Rc<Term>) -> Option<Rc<Term>> {
    let Some((step, rest)) = path.split_first() else {
        return Some(new);
    };
    Some(match (&**t, step) {
        (Term::Bit(b, s), Step::S) => bit(*b, replace_at(s, rest, new)?),
        (Term::Call(f, a, b), Step::A) => call(*f, replace_at(a, rest, new)?, b.clone()),
        (Term::Call(f, a, b), Step::B) => call(*f, a.clone(), replace_at(b, rest, new)?),
        _ => return None,
    })
}

/// Applies `s` to `t`, replacing all bound variables simultaneously.
pub fn subst(t: &Rc<Term>, s: &Subst) -> Rc<Term> {
    match &**t {
        Term::Var(x) => s
            .iter()
            .find(|(y, _)| y == x)
            .map_or_else(|| t.clone(), |(_, u)| u.clone()),
        Term::Bit(b, u) => bit(*b, subst(u, s)),
        Term::Call(f, a, b) => call(*f, subst(a, s), subst(b, s)),
        Term::E => t.clone(),
    }
}

/// Matches pattern `p` against `t` in one left-to-right walk, returning the
/// bindings under which `p` is identical to `t`.
pub fn pattern_match(p: &Rc<Term>, t: &Rc<Term>) -> Option<Vec<(u32, Rc<Term>)>> {
    fn walk(p: &Rc<Term>, t: &Rc<Term>, bindings: &mut Vec<(u32, Rc<Term>)>) -> bool {
        match (&**p, &**t) {
            (Term::Var(x), _) => match bindings.iter().find(|(y, _)| y == x) {
                Some((_, bound)) => bound == t,
                None => {
                    bindings.push((*x, t.clone()));
                    true
                }
            },
            (Term::E, Term::E) => true,
            (Term::Bit(b, p), Term::Bit(c, t)) => b == c && walk(p, t, bindings),
            (Term::Call(f, pa, pb), Term::Call(g, ta, tb)) => {
                f == g && walk(pa, ta, bindings) && walk(pb, tb, bindings)
            }
            _ => false,
        }
    }
    let mut bindings = Vec::new();
    walk(p, t, &mut bindings).then_some(bindings)
}
