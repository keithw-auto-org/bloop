//! Normalization: unfolding every call whose first argument starts with a
//! bit or is `e`, until none remain.
//!
//! A normal form doesn't depend on the order of unfolding, so this evaluator
//! chooses an efficient one:
//!
//! - Terms are hash-consed: every distinct node is stored once in a table,
//!   so a term is an index, equality is index comparison, and identical
//!   subterms are shared.
//! - A call whose arguments are both values is memoized by its function and
//!   argument indices, so each such call is unfolded at most once.
//! - The machine keeps its own stack of pending work in a vector, so deep
//!   recursion in a Bloop program can't overflow the Rust stack.
//! - A call's second argument is evaluated only when the chosen body needs
//!   it, at most once.
//!
//! The tables live for one normalization: the definitions and the term are
//! interned at the start, and the normal form converted back at the end.

use crate::term::{Tail, Term};
use std::collections::HashMap;

/// A function's bodies: `[base, step0, step1]`.
pub type Def = [Term; 3];

/// A term: the number of its node in the table.
type Id = u32;

/// A term node; children are the numbers of other nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    E,
    Bit(bool, Id),
    Var(u32),
    Call(u32, Id, Id),
}

/// The table of distinct nodes, with whether each is a literal (no
/// variables or calls), and an index for finding a node's number.
#[derive(Default)]
struct Store {
    nodes: Vec<(Node, bool)>,
    index: HashMap<Node, Id>,
}

impl Store {
    fn intern(&mut self, n: Node) -> Id {
        if let Some(&id) = self.index.get(&n) {
            return id;
        }
        let literal = match n {
            Node::E => true,
            Node::Bit(_, rest) => self.nodes[rest as usize].1,
            Node::Var(_) | Node::Call(..) => false,
        };
        let id = self.nodes.len() as Id;
        self.nodes.push((n, literal));
        self.index.insert(n, id);
        id
    }

    fn from_term(&mut self, t: &Term) -> Id {
        let tail = match &t.tail {
            Tail::E => self.intern(Node::E),
            Tail::Var(x) => self.intern(Node::Var(*x)),
            Tail::Call(f, a, b) => {
                let (a, b) = (self.from_term(a), self.from_term(b));
                self.intern(Node::Call(*f, a, b))
            }
        };
        (0..t.bits.len()).rev().fold(tail, |rest, i| self.intern(Node::Bit(t.bits.get(i), rest)))
    }

    fn to_term(&self, mut id: Id) -> Term {
        let mut bits = Vec::new();
        loop {
            match self.nodes[id as usize].0 {
                Node::Bit(b, rest) => {
                    bits.push(b);
                    id = rest;
                }
                Node::E => return Term::literal(bits.into_iter().collect()),
                Node::Var(x) => return Term::var(x).after(&bits.into_iter().collect()),
                Node::Call(f, a, b) => {
                    return Term::call(f, self.to_term(a), self.to_term(b))
                        .after(&bits.into_iter().collect());
                }
            }
        }
    }
}

/// An index into the bindings: the variables of the body being evaluated,
/// or `None` outside any body, where variables stand for themselves.
type Env = Option<u32>;

/// A body's variables: `v0` is a normal term, and `v1` the call's second argument.
struct Bindings {
    v0: Id,
    v1: Arg,
}

/// A call's second argument: a normal form, or the index of a thunk.
#[derive(Clone, Copy)]
enum Arg {
    Value(Id),
    Lazy(u32),
}

/// Code to evaluate in an environment, or its normal form once evaluated.
enum Thunk {
    Pending(Id, Env),
    Done(Id),
}

/// What to do with the next result.
enum Frame {
    /// Put this bit in front of it.
    Prefix(bool),
    /// It is the first argument of `fN`, whose second argument is this code in this environment.
    Apply(u32, Id, Env),
    /// It is the second argument of `fN a`, a call that can't unfold.
    Stuck(u32, Id),
    /// It is the value of this thunk.
    Fill(u32),
    /// It is the result of this call, `(f, a, b)`, to remember.
    Memo((u32, Id, Id)),
}

/// The next step: evaluate code in an environment, or return a normal form.
enum Control {
    Eval(Id, Env),
    Return(Id),
}

struct Machine {
    store: Store,
    defs: Vec<[Id; 3]>,
    bindings: Vec<Bindings>,
    thunks: Vec<Thunk>,
    stack: Vec<Frame>,
    memo: HashMap<(u32, Id, Id), Id>,
}

/// The normal form of `t`, unfolding calls of the functions in `defs`.
pub fn normalize(defs: &[Def], t: &Term) -> Term {
    let mut store = Store::default();
    let defs = defs.iter().map(|d| d.each_ref().map(|b| store.from_term(b))).collect();
    let t = store.from_term(t);
    let mut m = Machine {
        store,
        defs,
        bindings: Vec::new(),
        thunks: Vec::new(),
        stack: Vec::new(),
        memo: HashMap::new(),
    };
    let mut control = Control::Eval(t, None);
    loop {
        control = match control {
            Control::Eval(t, _) if m.store.nodes[t as usize].1 => Control::Return(t),
            Control::Eval(t, env) => match (m.store.nodes[t as usize].0, env) {
                (Node::Bit(b, rest), env) => {
                    m.stack.push(Frame::Prefix(b));
                    Control::Eval(rest, env)
                }
                (Node::E, _) => unreachable!("literals are handled above"),
                (Node::Var(_), None) => Control::Return(t),
                (Node::Var(0), Some(e)) => Control::Return(m.bindings[e as usize].v0),
                (Node::Var(_), Some(e)) => m.force(m.bindings[e as usize].v1),
                (Node::Call(f, a, b), env) => {
                    m.stack.push(Frame::Apply(f, b, env));
                    Control::Eval(a, env)
                }
            },
            Control::Return(v) => match m.stack.pop() {
                None => return m.store.to_term(v),
                Some(Frame::Prefix(b)) => Control::Return(m.store.intern(Node::Bit(b, v))),
                Some(Frame::Apply(f, b, env)) => m.apply(f, v, b, env),
                Some(Frame::Stuck(f, a)) => Control::Return(m.store.intern(Node::Call(f, a, v))),
                Some(Frame::Fill(i)) => {
                    m.thunks[i as usize] = Thunk::Done(v);
                    Control::Return(v)
                }
                Some(Frame::Memo(key)) => {
                    m.memo.insert(key, v);
                    Control::Return(v)
                }
            },
        }
    }
}

impl Machine {
    /// Unfolds `fN v b` if `v`'s shape is known, using a remembered result
    /// when both arguments are values; otherwise the call is stuck.
    fn apply(&mut self, f: u32, v: Id, b: Id, env: Env) -> Control {
        let v1 = self.suspend(b, env);
        let known = match v1 {
            Arg::Value(id) => Some(id),
            Arg::Lazy(i) => match self.thunks[i as usize] {
                Thunk::Done(id) => Some(id),
                Thunk::Pending(..) => None,
            },
        };
        if let Some(b) = known {
            if let Some(&result) = self.memo.get(&(f, v, b)) {
                return Control::Return(result);
            }
        }
        let [base, step0, step1] = self.defs[f as usize];
        let (body, v0) = match self.store.nodes[v as usize].0 {
            Node::Bit(bit, rest) => (if bit { step1 } else { step0 }, rest),
            Node::E => (base, v),
            _ => {
                self.stack.push(Frame::Stuck(f, v));
                return self.force(v1);
            }
        };
        if let Some(b) = known {
            self.stack.push(Frame::Memo((f, v, b)));
        }
        self.bindings.push(Bindings { v0, v1 });
        Control::Eval(body, Some(self.bindings.len() as u32 - 1))
    }

    /// The argument `code` in `env`, unevaluated unless it is already normal:
    /// a literal, or `v0`. For `v1`, the argument already bound is shared.
    fn suspend(&mut self, code: Id, env: Env) -> Arg {
        let (node, literal) = self.store.nodes[code as usize];
        if literal {
            return Arg::Value(code);
        }
        if let (Node::Var(x), Some(e)) = (node, env) {
            let b = &self.bindings[e as usize];
            return if x == 0 { Arg::Value(b.v0) } else { b.v1 };
        }
        self.thunks.push(Thunk::Pending(code, env));
        Arg::Lazy(self.thunks.len() as u32 - 1)
    }

    /// Returns an argument's normal form, evaluating it first if need be.
    fn force(&mut self, arg: Arg) -> Control {
        let i = match arg {
            Arg::Value(v) => return Control::Return(v),
            Arg::Lazy(i) => i,
        };
        match self.thunks[i as usize] {
            Thunk::Done(v) => Control::Return(v),
            Thunk::Pending(code, env) => {
                self.stack.push(Frame::Fill(i));
                Control::Eval(code, env)
            }
        }
    }
}
