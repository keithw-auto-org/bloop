//! Validating and checking commands against the table of facts.

use crate::eval::{Def, Memo, normalize};
use crate::store::{Id, Node, Store, Subst};
use crate::{Case, Command, Eqn, Fact, Result, Step, Term};

/// An equation `lhs = rhs`.
type Equation = (Id, Id);

/// The functions defined and the theorems derived so far, whose terms are
/// all in one store.
#[derive(Default)]
pub struct Checker {
    store: Store,
    /// Each function's `[base, step0, step1]`.
    defs: Vec<Def>,
    /// `None` for a theorem that has been forgotten.
    theorems: Vec<Option<Equation>>,
    /// Calls already unfolded: a cache, with no effect on what is accepted.
    memo: Memo,
    /// How many entries the store had after the last collection.
    kept: usize,
}

/// Collections wait until the store has at least this many entries, except in
/// debug builds, so that every test exercises them.
const MIN_COLLECTION: usize = if cfg!(debug_assertions) { 0 } else { 1 << 16 };

fn ensure(ok: bool, msg: &str) -> Result<()> {
    if ok { Ok(()) } else { Err(msg.into()) }
}

impl Checker {
    /// Validates and checks one command, adding the fact it makes, if any.
    pub fn run(&mut self, cmd: &Command) -> Result<()> {
        let theorem = match cmd {
            Command::Define(bodies) => return self.define(bodies),
            Command::Qed(eqn, lhs, rhs) => return self.qed(*eqn, lhs, rhs),
            Command::Rewrite(fact, path, eqn) => self.rewrite(fact, path, *eqn)?,
            Command::Induct(f, p, t, facts) => self.induct(*f, p, t, facts)?,
        };
        self.theorems.push(Some(theorem));
        Ok(())
    }

    /// Normalize a term using the current definitions, without creating a
    /// theorem. As with `statement`, writing out a shared result can be costly.
    pub fn normalize(&mut self, t: &Term) -> Result<Term> {
        let result = self.term(t).map(|id| {
            let value = normalize(&mut self.store, &self.defs, &mut self.memo, id);
            self.store.term(value)
        });
        self.collect_if_needed();
        result
    }

    /// What a fact states, if it exists: its left and right sides.
    ///
    /// This is for looking at proofs. The checker itself never needs it, and
    /// a term that shares subterms can be far larger written out like this.
    pub fn statement(&mut self, eqn: Eqn) -> Option<(Term, Term)> {
        let (lhs, rhs) = self.equation(eqn).ok()?;
        Some((self.store.term(lhs), self.store.term(rhs)))
    }

    /// Forgets theorem `tN`, which no later command may cite, and drops the
    /// terms no longer in use once they may be half of the store, and
    /// remembered normal forms once there are many.
    pub fn forget(&mut self, n: u32) {
        self.theorems[n as usize] = None;
        self.collect_if_needed();
    }

    fn collect_if_needed(&mut self) {
        self.memo.limit();
        if self.store.len() < MIN_COLLECTION.max(2 * self.kept) {
            return;
        }
        let theorems = self.theorems.iter_mut().flatten();
        let mut roots: Vec<&mut Id> = theorems.flat_map(|(lhs, rhs)| [lhs, rhs]).collect();
        roots.extend(self.defs.iter_mut().flatten());
        let moved = self.store.collect(roots.iter().map(|t| **t).chain(self.memo.leaps.roots()));
        for t in roots {
            *t = moved.get(*t).expect("roots are kept");
        }
        self.memo.update(&moved);
        self.kept = self.store.len();
    }

    fn define(&mut self, bodies: &[Term; 3]) -> Result<()> {
        let n = self.defs.len() as u32;
        let def @ [base, step0, step1] = bodies.each_ref().map(|t| self.store.add(t));
        let base_ok = self.store.all(base, |node| match node {
            Node::Var(x) => x == 1,
            Node::Call(f, ..) => f < n,
            Node::E | Node::Bit(..) => true,
        });
        ensure(base_ok, "define: base may use only v1 and earlier functions")?;
        // Guarded calls: a recursive call's first argument is exactly `v0`.
        let step_ok = |body| {
            self.store.all(body, |node| match node {
                Node::Var(x) => x <= 1,
                Node::Call(f, a, _) => f < n || f == n && self.store.node(a) == Node::Var(0),
                Node::E | Node::Bit(..) => true,
            })
        };
        ensure(
            step_ok(step0) && step_ok(step1),
            "define: a step may use only v0, v1, earlier functions, and guarded recursive calls",
        )?;
        self.defs.push(def);
        Ok(())
    }

    /// Adds a term to the store, validating that its functions are all defined.
    fn term(&mut self, t: &Term) -> Result<Id> {
        let t = self.store.add(t);
        let known = self.store.fns(t) <= self.defs.len() as u64;
        ensure(known, "call of an undefined function")?;
        Ok(t)
    }

    fn equation(&mut self, eqn: Eqn) -> Result<Equation> {
        match eqn {
            Eqn::Fn(f, case) => {
                let def = self.defs.get(f as usize).ok_or("equation of an undefined function")?;
                let body = def[case as usize];
                let (v0, v1) = (self.store.var(0), self.store.var(1));
                let arg = match case {
                    Case::E => self.store.e(),
                    Case::Zero => self.store.bit(false, v0),
                    Case::One => self.store.bit(true, v0),
                };
                Ok((self.store.call(f, arg, v1), body))
            }
            Eqn::Thm(n) => {
                let theorem = self.theorems.get(n as usize).copied().flatten();
                theorem.ok_or_else(|| "no such theorem".into())
            }
        }
    }

    fn fact(&mut self, fact: &Fact) -> Result<Equation> {
        match fact {
            Fact::Eqn(eqn) => self.equation(*eqn),
            Fact::Term(t) => self.term(t).map(|t| (t, t)),
        }
    }

    fn rewrite(&mut self, fact: &Fact, path: &[Step], eqn: Option<Eqn>) -> Result<Equation> {
        let (lhs, rhs) = self.fact(fact)?;
        let (left, path) = match path.split_first() {
            Some((Step::A, path)) => (true, path),
            Some((Step::B, path)) => (false, path),
            _ => return Err("rewrite: a path starts with A or B".into()),
        };
        let side = if left { lhs } else { rhs };
        let (part, context) =
            self.store.focus(side, path).ok_or("rewrite: the path doesn't exist")?;
        let new = match eqn {
            None => normalize(&mut self.store, &self.defs, &mut self.memo, part),
            Some(eqn) => {
                let (p, q) = self.equation(eqn)?;
                let forward = self.store.pattern_match(p, part).map(|s| (q, s));
                let (to, s) = forward
                    .or_else(|| self.store.pattern_match(q, part).map(|s| (p, s)))
                    .ok_or("rewrite: neither side of the equation matches")?;
                self.store.subst(to, &s)
            }
        };
        let side = context.fill(&mut self.store, new);
        Ok(if left { (side, rhs) } else { (lhs, side) })
    }

    fn induct(&mut self, f: u32, p: &Term, t: &Term, facts: &[Fact; 3]) -> Result<Equation> {
        let [base, step0, step1] =
            *self.defs.get(f as usize).ok_or("induct: undefined function")?;
        let (p, t) = (self.term(p)?, self.term(t)?);
        let (v0, v1) = (self.store.var(0), self.store.var(1));
        if p != v1 {
            // At a step, v0 names the suffix. A fixed parameter must have
            // the same value there as in the conclusion on the whole word.
            ensure(
                self.store.all(p, |node| node != Node::Var(0)),
                "induct: the parameter may not contain v0",
            )?;
            let changes_v1 = |node| matches!(node, Node::Call(g, _, q) if g == f && q != v1);
            let passes_v1 = |body| self.store.all(body, |node| !changes_v1(node));
            ensure(
                passes_v1(step0) && passes_v1(step1),
                "induct: with P other than v1, recursive calls must pass v1 unchanged",
            )?;
        }
        let (e, zero, one) =
            (self.store.e(), self.store.bit(false, v0), self.store.bit(true, v0));
        let mut case = |shape| self.store.subst(t, &Subst::from_iter([(0, shape)]));
        let lhs = [case(e), case(zero), case(one)];
        let rhs = [
            self.store.subst(base, &Subst::from_iter([(1, p)])),
            self.hypothesis(f, p, t, step0),
            self.hypothesis(f, p, t, step1),
        ];
        for (fact, expected) in facts.iter().zip(lhs.into_iter().zip(rhs)) {
            ensure(
                self.fact(fact)? == expected,
                "induct: a case doesn't state what the recursion requires",
            )?;
        }
        Ok((self.store.call(f, v0, p), t))
    }

    /// A step body of `fN` with `v1` replaced by `p`, and each recursive call
    /// replaced by the induction hypothesis: `t` itself, or, when `p` is `v1`,
    /// `t` with `v1` replaced by the call's (already replaced) second argument.
    fn hypothesis(&mut self, f: u32, p: Id, t: Id, body: Id) -> Id {
        let v1 = self.store.var(1);
        let var = |x| (x == 1).then_some(p);
        self.store.rebuild(body, var, |store, g, a, b| {
            if g != f {
                store.call(g, a, b)
            } else if p == v1 {
                store.subst(t, &Subst::from_iter([(1, b)]))
            } else {
                t
            }
        })
    }

    fn qed(&mut self, eqn: Eqn, lhs: &Term, rhs: &Term) -> Result<()> {
        let stated = (self.term(lhs)?, self.term(rhs)?);
        ensure(self.equation(eqn)? == stated, "qed: the fact states something else")
    }
}
