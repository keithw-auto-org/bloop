//! Normalization: unfolding every call whose first argument starts with a
//! bit or is `e`, until none remain.
//!
//! A normal form doesn't depend on the order of unfolding, so this evaluator
//! chooses an efficient one:
//!
//! - A call whose arguments are both values is remembered, for the rest of
//!   the check, by its function and arguments, so it is unfolded once.
//! - Pending work is kept in a vector, so deep recursion in a Bloop program
//!   can't overflow the Rust stack.
//! - The next few bits of a call's first argument are unfolded at once, if the
//!   same was done before for the same bits. See `leap`.
//! - A call's second argument is evaluated only when the chosen body needs
//!   it, at most once.
//! - The bindings and thunks made while evaluating a body are dropped when
//!   it returns, since a result is a term and never refers to them.

use crate::hash::{HashMap, Table};
use crate::leap::{Call, LENGTHS, Leap, Leaps, PARTS};
use crate::store::{Id, Moved, Node, Store};

/// A function's bodies: `[base, step0, step1]`.
pub type Def = [Id; 3];

/// Normal forms already found. Definitions never change, so an entry stays
/// right for the whole check.
#[derive(Clone, Default)]
pub struct Memo {
    /// For calls `fN a b` of normal terms.
    calls: Table<(u32, Id, Id), Id>,
    /// For calls outside any body, so that a shared subterm of the term
    /// being normalized is evaluated once.
    terms: HashMap<Id, Id>,
    pub leaps: Leaps,
    #[cfg(test)]
    pub applications: usize,
}

impl Memo {
    /// Forgets the normal forms of calls if there are many. Those of short
    /// strings would otherwise pile up forever, since a collection keeps them.
    /// This is only for between normalizations: one may rely on remembering
    /// its own calls to finish in reasonable time.
    pub fn limit(&mut self) {
        if self.calls.len() > 1 << 16 {
            self.calls.clear();
        }
        self.leaps.limit();
    }

    /// Updates the memo after a collection that `moved` each term, dropping
    /// what it knew about terms that are gone.
    pub fn update(&mut self, moved: &Moved) {
        let to = |t| moved.get(t);
        let terms = std::mem::take(&mut self.terms).into_iter();
        self.calls.change(|(f, a, b), v| Some(((f, to(a)?, to(b)?), to(v)?)));
        self.terms = terms.filter_map(|(t, v)| Some((to(t)?, to(v)?))).collect();
        self.leaps.update(moved);
    }
}

/// The variables of the body being evaluated, as an index into the
/// bindings, or `None` outside any body, where they stand for themselves.
type Env = Option<usize>;

/// A body's variables: `v0` is a normal term, and `v1` the call's second argument.
struct Bindings {
    v0: Id,
    v1: Arg,
}

/// A call's second argument: a normal term, or the index of a thunk.
#[derive(Clone, Copy)]
enum Arg {
    Value(Id),
    Lazy(usize),
}

/// Code to evaluate in an environment, or its normal form once evaluated.
#[derive(Clone, Copy)]
enum Thunk {
    Pending(Id, Env),
    Done(Id),
}

/// What to do with the next result.
enum Frame {
    /// Put this many bits in front of it, the last ones in `Machine::bits`.
    Bits(usize),
    /// Put the leading bits of this many terms in front of it, the last ones
    /// in `Machine::copies`.
    Copy(usize),
    /// It is the first argument of `fN`, whose second is this code in this environment.
    Apply(u32, Id, Env),
    /// It is the second argument of `fN a`, a call that can't unfold.
    Stuck(u32, Id),
    /// It is the value of this thunk.
    Fill(usize),
    /// It is the value of a body, or of one whose value is this one's, perhaps
    /// with bits in front. Drop the bindings and thunks made for it,
    /// leaving this many of each, and if the call's arguments were both
    /// normal, remember its normal form.
    Leave { bindings: usize, thunks: usize, call: Option<(u32, Id, Id)> },
    /// It is the normal form of this term outside any body, to remember.
    RememberTerm(Id),
    /// It is the second argument of `fN a`, whose next step needs it. There
    /// were this many thunks before it was made.
    Needed(u32, Id, usize),
}

/// The next step: evaluate code in an environment, or return a normal form.
enum Control {
    Eval(Id, Env),
    Return(Id),
}
use Control::{Eval, Return};

/// How to take the next step of a call.
enum Step {
    /// As usual.
    Unfold,
    /// Go on with this code, where v0 and v1 are these.
    Leap(Id, Id, Arg),
    /// The value has the leading bits of the first term, and then that of the
    /// same function of these.
    Again(Id, (Id, Arg)),
    /// First find out the second argument.
    Need,
}

/// The most leaps to be making at once, and the most work to do for one.
const MOST_MAKING: u32 = 8;

/// How often a leap has to be wanted before it's made, for each part of the
/// second argument that it takes. One that takes everything is less likely to
/// be of use again: to print a number for the second time, say.
const WANTED: [u32; PARTS as usize] = [1, 1, 4];
const MOST_WORK: u32 = 1 << 14;

/// A leap goes to a term with fewer calls than this, written out in full. The
/// same call may be in many places, which are evaluated one by one.
const MOST_CALLS: usize = 32;

struct Machine<'a> {
    store: &'a mut Store,
    defs: &'a [Def],
    memo: &'a mut Memo,
    bindings: Vec<Bindings>,
    thunks: Vec<Thunk>,
    stack: Vec<Frame>,
    /// The bits that the frames on the stack put in front of results.
    bits: Vec<bool>,
    /// The terms whose leading bits they put in front of results.
    copies: Vec<Id>,
    /// The leap being made, if one is: its function and which length it has.
    /// Then `more` says that it got stuck on v1.
    making: Option<(u32, usize)>,
    more: bool,
    /// How many leaps are being made, each for one before.
    depth: u32,
    /// The terms v0 and v1.
    vars: [Id; 2],
}

/// The normal form of `t`, unfolding calls of the functions in `defs`.
pub fn normalize(store: &mut Store, defs: &[Def], memo: &mut Memo, t: Id) -> Id {
    let (bindings, thunks, stack) = (Vec::new(), Vec::new(), Vec::new());
    let (bits, copies) = (Vec::new(), Vec::new());
    memo.leaps.plan(store, defs);
    let (making, more, depth) = (None, false, 0);
    let vars = [0, 1].map(|x| store.var(x));
    let mut m = Machine {
        store,
        defs,
        memo,
        bindings,
        thunks,
        stack,
        bits,
        copies,
        making,
        more,
        depth,
        vars,
    };
    let mut control = Eval(t, None);
    loop {
        control = match control {
            Eval(t, env) => m.eval(t, env),
            Return(v) => match m.stack.pop() {
                Some(frame) => m.resume(frame, v),
                None => return v,
            },
        }
    }
}

impl Machine<'_> {
    fn eval(&mut self, t: Id, env: Env) -> Control {
        if self.store.is_literal(t) {
            return Return(t);
        }
        match (self.store.node(t), env) {
            (Node::Bit(b, rest), _) => {
                self.bits.push(b);
                match self.stack.last_mut() {
                    Some(Frame::Bits(n)) => *n += 1,
                    _ => self.stack.push(Frame::Bits(1)),
                }
                Eval(rest, env)
            }
            (Node::Call(f, a, b), _) => {
                if env.is_none() {
                    if let Some(&v) = self.memo.terms.get(&t) {
                        return Return(v);
                    }
                    self.stack.push(Frame::RememberTerm(t));
                }
                self.stack.push(Frame::Apply(f, b, env));
                Eval(a, env)
            }
            (Node::Var(0), Some(env)) => Return(self.bindings[env].v0),
            (Node::Var(_), Some(env)) => self.force(self.bindings[env].v1),
            (Node::Var(_), None) | (Node::E, _) => Return(t),
        }
    }

    fn resume(&mut self, frame: Frame, v: Id) -> Control {
        match frame {
            Frame::Bits(n) => {
                let start = self.bits.len() - n;
                let v = self.store.bits(&self.bits[start..], v);
                self.bits.truncate(start);
                Return(v)
            }
            Frame::Copy(n) => {
                let start = self.copies.len() - n;
                let copies = self.copies[start..].iter().rev();
                let v = copies.fold(v, |v, &t| self.store.copy_bits(t, v));
                self.copies.truncate(start);
                Return(v)
            }
            Frame::Apply(f, b, env) => {
                let thunks = self.thunks.len();
                let b = self.suspend(b, env);
                self.apply(f, v, b, thunks)
            }
            Frame::Stuck(f, a) => Return(self.store.call(f, a, v)),
            Frame::Fill(i) => {
                self.thunks[i] = Thunk::Done(v);
                Return(v)
            }
            Frame::Leave { bindings, thunks, call } => {
                self.bindings.truncate(bindings);
                self.thunks.truncate(thunks);
                if let Some(call) = call {
                    self.memo.calls.insert(call, v);
                }
                Return(v)
            }
            Frame::Needed(f, a, thunks) => self.apply(f, a, Arg::Value(v), thunks),
            Frame::RememberTerm(t) => {
                self.memo.terms.insert(t, v);
                Return(v)
            }
        }
    }

    /// Unfolds the call `fN a b`, for a normal term `a`, if `a`'s shape is
    /// known. There were `thunks` thunks before `b` was made.
    fn apply(&mut self, f: u32, mut a: Id, mut b: Arg, thunks: usize) -> Control {
        #[cfg(test)]
        {
            self.memo.applications += 1;
        }
        if self.memo.leaps.plan_for(f).copies {
            if let Node::Bit(..) = self.store.node(a) {
                self.copy(a);
                a = self.store.skip_bits(a);
            }
        }
        let [base, step0, step1] = self.defs[f as usize];
        let (body, v0) = match self.store.node(a) {
            Node::E => (base, a),
            Node::Bit(false, rest) => (step0, rest),
            Node::Bit(true, rest) => (step1, rest),
            // The call is stuck, once its second argument is normal.
            Node::Var(_) | Node::Call(..) => {
                self.more |= self.making.is_some() && self.store.node(a) == Node::Var(1);
                self.stack.push(Frame::Stuck(f, a));
                return self.force(b);
            }
        };
        let call = match b {
            Arg::Value(b) => Some((f, a, b)),
            Arg::Lazy(_) => None,
        };
        if let Some(v) = call.and_then(|call| self.memo.calls.get(&call)) {
            return Return(v);
        }
        let (code, v0, v1) = match self.leap(f, a, b) {
            // A different prefix may have taught the cache to ask for b.
            // Only force it if this body will evaluate it anyway.
            Step::Need if self.needs_parameter(body) => {
                self.stack.push(Frame::Needed(f, a, thunks));
                return self.force(b);
            }
            Step::Unfold | Step::Need => (body, v0, b),
            Step::Leap(code, v0, v1) => (code, v0, v1),
            Step::Again(mut out, mut next) => {
                // Take one leap after another, as long as they lead to more.
                // This is where a state machine written in Bloop runs.
                self.remember(call, thunks);
                loop {
                    self.copy(out);
                    (a, b) = next;
                    match self.leap(f, a, b) {
                        Step::Again(more, after) => (out, next) = (more, after),
                        _ => return self.apply(f, a, b, self.thunks.len()),
                    }
                }
            }
        };
        self.remember(call, thunks);
        self.bindings.push(Bindings { v0, v1 });
        Eval(code, Some(self.bindings.len() - 1))
    }

    /// A sufficient test for strictness. Evaluating a term always evaluates
    /// the tail of its bits and the first argument of each call on this path.
    /// In particular, the printer consults the stack to decide what to emit.
    fn needs_parameter(&self, mut body: Id) -> bool {
        loop {
            match self.store.node(self.store.skip_bits(body)) {
                Node::Call(_, a, _) => body = a,
                Node::Var(1) => return true,
                _ => return false,
            }
        }
    }

    /// Puts the leading bits of `t` in front of the next result.
    fn copy(&mut self, t: Id) {
        self.copies.push(t);
        match self.stack.last_mut() {
            Some(Frame::Copy(n)) => *n += 1,
            _ => self.stack.push(Frame::Copy(1)),
        }
    }

    /// Like `leave`, and remembers the value as that of `call`, if there is one.
    fn remember(&mut self, call: Option<(u32, Id, Id)>, thunks: usize) {
        if call.is_some() {
            let bindings = self.bindings.len();
            self.stack.push(Frame::Leave { bindings, thunks, call });
        } else {
            self.leave(thunks);
        }
    }

    /// Drops what is made from now on once the value of a body is known.
    ///
    /// If this value is about to become another body's, that one's `Leave`
    /// drops all that this one would. Then a function that puts bits in front
    /// of its recursive call's value takes no more stack for each.
    fn leave(&mut self, thunks: usize) {
        let leaving = matches!(
            &self.stack[..],
            [.., Frame::Leave { .. }]
                | [.., Frame::Leave { .. }, Frame::Bits(_) | Frame::Copy(_)]
        );
        if !leaving {
            let bindings = self.bindings.len();
            self.stack.push(Frame::Leave { bindings, thunks, call: None });
        }
    }

    /// The best next step for `fN a b`.
    fn leap(&mut self, f: u32, a: Id, b: Arg) -> Step {
        let plan = *self.memo.leaps.plan_for(f);
        for length in (plan.shortest..LENGTHS.len()).rev() {
            // A leap is made from others, but not from itself or longer ones.
            if self.making.is_some_and(|(g, making)| g == f && length >= making) {
                continue;
            }
            let split = self.store.split_at(a, LENGTHS[length], self.vars[0]);
            let Some((bits, rest)) = split else { continue };
            match self.find(f, bits, rest, b, length) {
                Step::Unfold => {}
                step => return step,
            }
        }
        Step::Unfold
    }

    /// The leap for `fN bits.v0 b`, if it is known or this makes it.
    fn find(&mut self, f: u32, bits: Id, rest: Id, b: Arg, length: usize) -> Step {
        let v1 = self.vars[1];
        let b = match b {
            Arg::Lazy(i) => match self.thunks[i] {
                Thunk::Done(v) => Arg::Value(v),
                Thunk::Pending(..) => b,
            },
            b => b,
        };
        for part in self.memo.leaps.plan_for(f).part[length]..PARTS {
            let (top, below) = match (part, b) {
                (0, _) => (v1, b),
                (_, Arg::Lazy(_)) => return Step::Need,
                (1, Arg::Value(b)) => match self.store.split_at(b, 8, v1) {
                    Some((top, below)) => (top, Arg::Value(below)),
                    None => continue,
                },
                (_, Arg::Value(whole)) if self.store.is_closed(whole) => (whole, b),
                _ => return Step::Unfold,
            };
            let call = Call { f, a: bits, b: top };
            let Some((i, mut leap)) = self.memo.leaps.get(call) else { return Step::Unfold };
            if let Leap::Wanted(times) = leap {
                if self.depth == MOST_MAKING || times < WANTED[usize::from(part)] {
                    self.memo.leaps.set(i, Leap::Wanted(times + 1));
                    return Step::Unfold;
                }
                let made = self.make(call, length);
                self.memo.leaps.set(i, made);
                leap = made;
                if let (Leap::More, 0) = (leap, part) {
                    self.memo.leaps.plan_for(f).part[length] = 1;
                }
            }
            if let Leap::To(to) = leap {
                #[cfg(test)]
                {
                    self.memo.leaps.used += 1;
                }
                return Step::Leap(to, rest, below);
            }
            if let Leap::Again(out, next) = leap {
                #[cfg(test)]
                {
                    self.memo.leaps.used += 1;
                }
                let next = match below {
                    _ if self.store.is_closed(next) => Arg::Value(next),
                    Arg::Value(below) => Arg::Value(self.store.copy_bits(next, below)),
                    Arg::Lazy(_) if next == v1 => below,
                    // Replay the full residual to put bits in front of a thunk
                    // without forcing it just to take a shortcut.
                    Arg::Lazy(_) => return Step::Leap(out, rest, below),
                };
                return Step::Again(out, (rest, next));
            }
        }
        Step::Unfold
    }

    /// `Leap::Again` for the normal form v of a call of `fN`, if v has that shape.
    fn again(&self, f: u32, v: Id) -> Option<Leap> {
        let Node::Call(g, a, b) = self.store.node(self.store.skip_bits(v)) else { return None };
        let then = self.store.skip_bits(b);
        let same = g == f && a == self.vars[0];
        let next = then == self.vars[1] || self.store.is_closed(b);
        (same && next).then_some(Leap::Again(v, b))
    }

    /// Specialization can duplicate a recursive call even if the step
    /// mentions it only once. Replaying both copies with lazy arguments
    /// would lose sharing at every leap.
    fn small_and_linear(&self, f: u32, v: Id) -> bool {
        let mut recursive = false;
        for (i, g) in self.store.calls(v).enumerate() {
            if i + 1 >= MOST_CALLS || (g == f && recursive) {
                return false;
            }
            recursive |= g == f;
        }
        true
    }

    /// Makes a leap: normalizes the call, as far as its variables allow.
    fn make(&mut self, call: Call, length: usize) -> Leap {
        let mut m = Machine {
            store: &mut *self.store,
            defs: self.defs,
            memo: &mut *self.memo,
            bindings: Vec::new(),
            thunks: Vec::new(),
            stack: Vec::new(),
            bits: Vec::new(),
            copies: Vec::new(),
            making: Some((call.f, length)),
            more: false,
            depth: self.depth + 1,
            vars: self.vars,
        };
        let mut control = m.apply(call.f, call.a, Arg::Value(call.b), 0);
        for work in 0..MOST_WORK {
            control = match control {
                Eval(t, env) => m.eval(t, env),
                Return(v) => match m.stack.pop() {
                    Some(frame) => m.resume(frame, v),
                    None if m.more => return Leap::More,
                    None if !m.small_and_linear(call.f, v) => break,
                    None => {
                        self.memo.leaps.plan_for(call.f).made(length, work);
                        return self.again(call.f, v).unwrap_or(Leap::To(v));
                    }
                },
            };
            if m.more {
                return Leap::More;
            }
        }
        // Whatever this function does, it isn't good at leaping.
        self.memo.leaps.plan_for(call.f).shortest = LENGTHS.len();
        Leap::More
    }

    /// The argument `code` in `env`, left unevaluated unless its normal form
    /// is at hand: it is a literal, a variable, bits and then one of those, or
    /// already evaluated.
    fn suspend(&mut self, code: Id, env: Env) -> Arg {
        if self.store.is_literal(code) {
            return Arg::Value(code);
        }
        match (self.store.node(code), env) {
            (Node::Var(0), Some(env)) => Arg::Value(self.bindings[env].v0),
            (Node::Var(_), Some(env)) => match self.bindings[env].v1 {
                Arg::Lazy(i) => match self.thunks[i] {
                    Thunk::Done(v) => Arg::Value(v),
                    Thunk::Pending(..) => Arg::Lazy(i),
                },
                value => value,
            },
            (Node::Var(_), None) => Arg::Value(code),
            (Node::Bit(..), Some(_)) => {
                let (bits, head) = self.store.split_bits(code);
                if let Node::Var(_) = self.store.node(head) {
                    if let Arg::Value(v) = self.suspend(head, env) {
                        return Arg::Value(self.store.bits(&bits, v));
                    }
                }
                self.delay(code, env)
            }
            _ => self.delay(code, env),
        }
    }

    fn delay(&mut self, code: Id, env: Env) -> Arg {
        self.thunks.push(Thunk::Pending(code, env));
        Arg::Lazy(self.thunks.len() - 1)
    }

    /// Returns an argument's normal form, evaluating it first if need be.
    fn force(&mut self, arg: Arg) -> Control {
        match arg {
            Arg::Value(v) => Return(v),
            Arg::Lazy(i) => match self.thunks[i] {
                Thunk::Done(v) => Return(v),
                Thunk::Pending(code, env) => {
                    self.stack.push(Frame::Fill(i));
                    Eval(code, env)
                }
            },
        }
    }
}
