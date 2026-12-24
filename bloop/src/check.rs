//! Validating and checking commands against the table of facts.

use crate::term::{at, bit, call, e, pattern_match, replace_at, subst, var};
use crate::{Case, Command, Eqn, Fact, Result, Step, Term};
use std::rc::Rc;

/// An equation `lhs = rhs`.
type Equation = (Rc<Term>, Rc<Term>);

/// The checker's entire state: the functions defined and the theorems derived so far.
#[derive(Default)]
pub struct Checker {
    /// Each function's `[base, step0, step1]`.
    defs: Vec<[Rc<Term>; 3]>,
    theorems: Vec<Equation>,
}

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
        self.theorems.push(theorem);
        Ok(())
    }

    fn num_defs(&self) -> u32 {
        self.defs.len() as u32
    }

    fn define(&mut self, [base, step0, step1]: &[Rc<Term>; 3]) -> Result<()> {
        let n = self.num_defs();
        let base_ok = base.all(&|t| match t {
            Term::Var(x) => *x == 1,
            Term::Call(f, ..) => *f < n,
            _ => true,
        });
        ensure(
            base_ok,
            "define: base may use only v1 and earlier functions",
        )?;
        // Guarded calls: a recursive call's first argument is exactly `v0`.
        let step_ok = |body: &Rc<Term>| {
            body.all(&|t| match t {
                Term::Var(x) => *x <= 1,
                Term::Call(f, a, _) => *f < n || *f == n && **a == Term::Var(0),
                _ => true,
            })
        };
        ensure(
            step_ok(step0) && step_ok(step1),
            "define: a step may use only v0, v1, earlier functions, and guarded recursive calls",
        )?;
        self.defs.push([base.clone(), step0.clone(), step1.clone()]);
        Ok(())
    }

    /// Validates that every call in `t` is of a function already defined.
    fn known(&self, t: &Term) -> Result<()> {
        let n = self.num_defs();
        ensure(
            t.all(&|t| !matches!(t, Term::Call(f, ..) if *f >= n)),
            "call of an undefined function",
        )
    }

    fn equation(&self, eqn: Eqn) -> Result<Equation> {
        match eqn {
            Eqn::Fn(f, case) => {
                let body = self
                    .defs
                    .get(f as usize)
                    .ok_or("equation of an undefined function")?;
                let arg = match case {
                    Case::E => e(),
                    Case::Zero => bit(false, var(0)),
                    Case::One => bit(true, var(0)),
                };
                Ok((call(f, arg, var(1)), body[case as usize].clone()))
            }
            Eqn::Thm(n) => self
                .theorems
                .get(n as usize)
                .cloned()
                .ok_or_else(|| "no such theorem yet".into()),
        }
    }

    fn fact(&self, fact: &Fact) -> Result<Equation> {
        match fact {
            Fact::Eqn(eqn) => self.equation(*eqn),
            Fact::Term(t) => {
                self.known(t)?;
                Ok((t.clone(), t.clone()))
            }
        }
    }

    fn rewrite(&self, fact: &Fact, path: &[Step], eqn: Option<Eqn>) -> Result<Equation> {
        let (lhs, rhs) = self.fact(fact)?;
        let (left, rest) = match path.split_first() {
            Some((Step::A, rest)) => (true, rest),
            Some((Step::B, rest)) => (false, rest),
            _ => return Err("rewrite: a path starts with A or B".into()),
        };
        let side = if left { &lhs } else { &rhs };
        let part = at(side, rest).ok_or("rewrite: the path doesn't exist")?;
        let new = match eqn {
            None => self.normalize(part),
            Some(eqn) => {
                let (p, q) = self.equation(eqn)?;
                let instance = |from, to| pattern_match(from, part).map(|s| subst(to, &s));
                instance(&p, &q)
                    .or_else(|| instance(&q, &p))
                    .ok_or("rewrite: neither side of the equation matches")?
            }
        };
        let side = replace_at(side, rest, new).expect("the path exists");
        Ok(if left { (side, rhs) } else { (lhs, side) })
    }

    fn normalize(&self, t: &Rc<Term>) -> Rc<Term> {
        self.eval(t, None)
    }

    /// Normalizes `t`, with `v0` and `v1` bound to normal terms by `env` inside
    /// a function body, or left as they are when `env` is `None`.
    fn eval(&self, t: &Rc<Term>, env: Option<&[Rc<Term>; 2]>) -> Rc<Term> {
        match &**t {
            Term::E => t.clone(),
            Term::Bit(b, s) => bit(*b, self.eval(s, env)),
            Term::Var(x) => env.map_or_else(|| t.clone(), |env| env[*x as usize].clone()),
            Term::Call(f, a, b) => self.apply(*f, self.eval(a, env), self.eval(b, env)),
        }
    }

    /// Unfolds the call `f a b` of normal terms when `a`'s shape is known.
    fn apply(&self, f: u32, a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
        let [base, step0, step1] = &self.defs[f as usize];
        match &*a {
            Term::E => self.eval(base, Some(&[e(), b])),
            Term::Bit(false, s) => self.eval(step0, Some(&[s.clone(), b])),
            Term::Bit(true, s) => self.eval(step1, Some(&[s.clone(), b])),
            _ => call(f, a, b),
        }
    }

    fn induct(&self, f: u32, p: &Rc<Term>, t: &Rc<Term>, facts: &[Fact; 3]) -> Result<Equation> {
        let [base, step0, step1] = self
            .defs
            .get(f as usize)
            .ok_or("induct: undefined function")?;
        self.known(p)?;
        self.known(t)?;
        if **p != Term::Var(1) {
            let passes_v1 = |body: &Rc<Term>| {
                body.all(&|t| !matches!(t, Term::Call(g, _, q) if *g == f && **q != Term::Var(1)))
            };
            ensure(
                passes_v1(step0) && passes_v1(step1),
                "induct: with P other than v1, recursive calls must pass v1 unchanged",
            )?;
        }
        let expected = [
            (subst(t, &[(0, e())]), subst(base, &[(1, p.clone())])),
            (
                subst(t, &[(0, bit(false, var(0)))]),
                hypothesis(f, p, t, step0),
            ),
            (
                subst(t, &[(0, bit(true, var(0)))]),
                hypothesis(f, p, t, step1),
            ),
        ];
        for (fact, expected) in facts.iter().zip(expected) {
            ensure(
                self.fact(fact)? == expected,
                "induct: a case doesn't state what the recursion requires",
            )?;
        }
        Ok((call(f, var(0), p.clone()), t.clone()))
    }

    fn qed(&self, eqn: Eqn, lhs: &Rc<Term>, rhs: &Rc<Term>) -> Result<()> {
        self.known(lhs)?;
        self.known(rhs)?;
        ensure(
            self.equation(eqn)? == (lhs.clone(), rhs.clone()),
            "qed: the fact states something else",
        )
    }
}

/// A step body of `fN` with `v1` replaced by `p`, and each recursive call
/// replaced by the induction hypothesis: `t` itself, or, when `p` is `v1`,
/// `t` with `v1` replaced by the call's (already replaced) second argument.
fn hypothesis(f: u32, p: &Rc<Term>, t: &Rc<Term>, body: &Rc<Term>) -> Rc<Term> {
    let go = |u| hypothesis(f, p, t, u);
    match &**body {
        Term::Call(g, _, q) if *g == f => match **p {
            Term::Var(1) => subst(t, &[(1, go(q))]),
            _ => t.clone(),
        },
        Term::Call(g, a, b) => call(*g, go(a), go(b)),
        Term::Bit(b, s) => bit(*b, go(s)),
        Term::Var(1) => p.clone(),
        Term::E | Term::Var(_) => body.clone(),
    }
}
