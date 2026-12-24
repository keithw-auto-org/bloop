//! Normalization: unfolding every call whose first argument starts with a
//! bit or is `e`, until none remain.
//!
//! A normal form doesn't depend on the order of unfolding, so this evaluator
//! chooses an efficient one. It keeps its own stack of pending work on the
//! heap rather than recursing, so a deep recursion in a Bloop program can't
//! overflow the Rust stack. And it evaluates a call's second argument only
//! when the chosen body needs it, at most once: so in `f3 c x` (`and`), `x`
//! is never computed when `c` is empty.
//!
//! The code being evaluated (function bodies, and the term being normalized)
//! is borrowed throughout; only values are built.

use crate::term::{Bits, Tail, Term};
use std::cell::RefCell;
use std::rc::Rc;

/// A function's bodies: `[base, step0, step1]`.
pub type Def = [Term; 3];

/// The variables of a body being evaluated: `v0` is a normal term, and `v1`
/// is the call's second argument. Outside a body, there are none, and
/// variables stand for themselves.
type Env<'a> = Option<Rc<Bindings<'a>>>;

struct Bindings<'a> {
    v0: Term,
    v1: Arg<'a>,
}

/// A call's second argument: a normal form, or a thunk to evaluate when needed.
#[derive(Clone)]
enum Arg<'a> {
    Value(Term),
    Lazy(Rc<RefCell<Thunk<'a>>>),
}

/// Code to evaluate in an environment, or its normal form once evaluated.
enum Thunk<'a> {
    Pending(&'a Term, Env<'a>),
    Done(Term),
}

/// What to do with the next result.
enum Frame<'a> {
    /// Put these bits in front of it.
    Prefix(&'a Bits),
    /// It is the first argument of `fN`, whose second argument is this code in this environment.
    Apply(u32, &'a Term, Env<'a>),
    /// It is the second argument of `fN a`, a call that can't unfold.
    Stuck(u32, Term),
    /// It is this thunk's value.
    Fill(Rc<RefCell<Thunk<'a>>>),
}

/// The next step: evaluate code in an environment, or return a normal form.
enum Control<'a> {
    Eval(&'a Term, Env<'a>),
    Return(Term),
}

/// The normal form of `t`, unfolding calls of the functions in `defs`.
pub fn normalize<'a>(defs: &'a [Def], t: &'a Term) -> Term {
    let mut stack = Vec::new();
    let mut control = Control::Eval(t, None);
    loop {
        control = match control {
            // A literal is already normal.
            Control::Eval(t, _) if t.tail == Tail::E => Control::Return(t.clone()),
            Control::Eval(t, env) => {
                if !t.bits.is_empty() {
                    stack.push(Frame::Prefix(&t.bits));
                }
                match &t.tail {
                    Tail::E => unreachable!("literals are handled above"),
                    Tail::Var(x) => match &env {
                        None => Control::Return(Term::var(*x)),
                        Some(b) if *x == 0 => Control::Return(b.v0.clone()),
                        Some(b) => force(&b.v1, &mut stack),
                    },
                    Tail::Call(f, a, b) => {
                        stack.push(Frame::Apply(*f, b, env.clone()));
                        Control::Eval(a, env)
                    }
                }
            }
            Control::Return(v) => match stack.pop() {
                None => return v,
                Some(Frame::Prefix(bits)) => Control::Return(v.after(bits)),
                Some(Frame::Apply(f, b, env)) => {
                    let v1 = suspend(b, &env);
                    let [base, step0, step1] = &defs[f as usize];
                    if !v.bits.is_empty() {
                        let step = if v.bits.get(0) { step1 } else { step0 };
                        let v0 = Term { bits: v.bits.suffix(), tail: v.tail };
                        Control::Eval(step, Some(Rc::new(Bindings { v0, v1 })))
                    } else if v.tail == Tail::E {
                        Control::Eval(base, Some(Rc::new(Bindings { v0: v, v1 })))
                    } else {
                        // The first argument is a variable or a stuck call: the
                        // call is stuck too, once its second argument is normal.
                        stack.push(Frame::Stuck(f, v));
                        force(&v1, &mut stack)
                    }
                }
                Some(Frame::Stuck(f, a)) => Control::Return(Term::call(f, a, v)),
                Some(Frame::Fill(thunk)) => {
                    *thunk.borrow_mut() = Thunk::Done(v.clone());
                    Control::Return(v)
                }
            },
        }
    }
}

/// The argument `code` in `env`, unevaluated unless it is already normal: a
/// literal, or `v0`. For `v1`, the argument already bound is shared.
fn suspend<'a>(code: &'a Term, env: &Env<'a>) -> Arg<'a> {
    if code.tail == Tail::E {
        return Arg::Value(code.clone());
    }
    if let (true, Tail::Var(x), Some(b)) = (code.bits.is_empty(), &code.tail, env) {
        return if *x == 0 { Arg::Value(b.v0.clone()) } else { b.v1.clone() };
    }
    Arg::Lazy(Rc::new(RefCell::new(Thunk::Pending(code, env.clone()))))
}

/// Returns an argument's normal form, evaluating it first if need be.
fn force<'a>(arg: &Arg<'a>, stack: &mut Vec<Frame<'a>>) -> Control<'a> {
    let thunk = match arg {
        Arg::Value(v) => return Control::Return(v.clone()),
        Arg::Lazy(thunk) => thunk,
    };
    match &*thunk.borrow() {
        Thunk::Done(v) => Control::Return(v.clone()),
        Thunk::Pending(code, env) => {
            stack.push(Frame::Fill(thunk.clone()));
            Control::Eval(code, env.clone())
        }
    }
}
