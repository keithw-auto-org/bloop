//! Tactics for generating Bloop proofs.
//!
//! A `Prover` builds a proof one command at a time. It runs each command in a
//! checker as it goes and asks the checker what each new theorem says, so it
//! never has to work that out itself. Nothing here needs to be trusted: what
//! matters is that the checker accepts the finished proof, and what its `qed`s
//! say. A tactic that can't do its job panics and says where it got stuck.
//!
//! - `inst`, `sym`, `trans`, `join` and `within` make new equations from old:
//!   by substitution, by symmetry and transitivity, and inside a larger term.
//! - `simp` normalizes a term and rewrites it with the rules added so far.
//! - `prove` simplifies both sides of an equation, and splits into cases on
//!   the variables that block them. See `use_cases`.
//! - `induct` proves that a term follows a function's recursion, and `both`
//!   that two terms do, so that they are equal.
//! - `define` and `table` define functions.
//! - `finish` gives the proof, without anything that its `qed`s don't need.
//!
//! Terms use `v0` for the variable of an induction. Nothing is defined or
//! proved twice: doing it again gives what was made the first time.

use bloop::{Case, Checker, Command, Eqn, Fact, Step, Tail, Term, encode, pack};
use std::collections::HashMap;
use std::rc::Rc;

/// Which variables to split on, the preferred one first, and how many times each.
pub type Splits = [(u32, u32)];

/// A theorem `l = r`.
#[derive(Clone, Debug)]
pub struct Thm {
    pub n: u32,
    pub l: Rc<Term>,
    pub r: Rc<Term>,
}

pub const E: Term = Term::e();
pub const V0: Term = Term::var(0);
pub const V1: Term = Term::var(1);
pub const V2: Term = Term::var(2);
pub const V3: Term = Term::var(3);
pub const V4: Term = Term::var(4);

/// Marks places in a term, for `within`.
pub const HOLE: Term = Term::var(9);

/// `fN a b`.
pub fn call(f: u32, a: &Term, b: &Term) -> Term {
    Term::call(f, a.clone(), b.clone())
}

/// `fN a e`, for a function of one argument.
pub fn one(f: u32, a: &Term) -> Term {
    call(f, a, &E)
}

/// `bits`, then `t`. Panics if a character is neither 0 nor 1.
pub fn lit(bits: &str, t: &Term) -> Term {
    let bit = |b| match b {
        b'0' => false,
        b'1' => true,
        _ => panic!("invalid bit in {bits:?}"),
    };
    t.clone().after(bits.bytes().map(bit))
}

type Bindings = Vec<(u32, Term)>;

/// Applies a substitution.
pub fn subst(t: &Term, s: &[(u32, Term)]) -> Term {
    let tail = match &t.tail {
        Tail::Var(x) => {
            let bound = s.iter().find(|(y, _)| x == y);
            bound.map_or(Term::var(*x), |(_, u)| u.clone())
        }
        Tail::Call(f, a, b) => Term::call(*f, subst(a, s), subst(b, s)),
        Tail::E => E,
    };
    tail.after(t.bits.clone())
}

fn matches(p: &Term, t: &Term, s: &mut Bindings) -> bool {
    let Some(rest) = t.bits.strip_prefix(&p.bits[..]) else { return false };
    match (&p.tail, &t.tail) {
        (Tail::Var(x), tail) => {
            let part = Term { bits: rest.to_vec(), tail: tail.clone() };
            match s.iter().find(|(y, _)| x == y) {
                Some((_, bound)) => *bound == part,
                None => {
                    s.push((*x, part));
                    true
                }
            }
        }
        (Tail::E, Tail::E) => rest.is_empty(),
        (Tail::Call(f, a, b), Tail::Call(g, c, d)) => {
            rest.is_empty() && f == g && matches(a, c, s) && matches(b, d, s)
        }
        _ => false,
    }
}

/// The path to the first part of `t`, innermost first, that a rule matches.
fn find(t: &Term, rules: &[&Thm], path: &mut Vec<Step>) -> Option<u32> {
    let depth = path.len();
    path.extend(vec![Step::S; t.bits.len()]);
    if let Tail::Call(f, a, b) = &t.tail {
        for (step, arg) in [(Step::A, a), (Step::B, b)] {
            path.push(step);
            if let Some(n) = find(arg, rules, path) {
                return Some(n);
            }
            path.pop();
        }
        // A rule's left side is a call, so its function has to be the same.
        let same = |r: &&&Thm| matches!(&r.l.tail, Tail::Call(g, ..) if g == f);
        let mut candidates = rules.iter().filter(same).peekable();
        if candidates.peek().is_some() {
            let whole = Term { bits: Vec::new(), tail: t.tail.clone() };
            if let Some(rule) = candidates.find(|r| matches(&r.l, &whole, &mut Vec::new())) {
                return Some(rule.n);
            }
        }
    }
    path.truncate(depth);
    None
}

/// The paths to every `v9` in `c`, which is at `path`.
fn holes(c: &Term, path: &[Step]) -> Vec<Vec<Step>> {
    let path = [path, &vec![Step::S; c.bits.len()]].concat();
    match &c.tail {
        Tail::Var(9) => vec![path],
        Tail::Call(_, a, b) => {
            let below = |step, t| holes(t, &[&path[..], &[step]].concat());
            [below(Step::A, a), below(Step::B, b)].concat()
        }
        _ => Vec::new(),
    }
}

/// The variables that calls in `t` are stuck on, outermost first.
fn stuck_on(t: &Term, vars: &mut Vec<u32>) {
    if let Tail::Call(_, a, b) = &t.tail {
        if let (true, Tail::Var(x)) = (a.bits.is_empty(), &a.tail) {
            vars.push(*x);
        }
        stuck_on(a, vars);
        stuck_on(b, vars);
    }
}

/// `t` with the variable `x` in place of each `call`.
fn replace_all(t: &Term, call: &Term, x: u32) -> Term {
    if t.tail == call.tail {
        return Term::var(x).after(t.bits.clone());
    }
    match &t.tail {
        Tail::Call(f, a, b) => {
            let [a, b] = [a, b].map(|part| replace_all(part, call, x));
            Term::call(*f, a, b).after(t.bits.clone())
        }
        _ => t.clone(),
    }
}

/// The first variable that `splits` allows splitting on and that calls in
/// `terms` are stuck on, and the splits allowed after that.
fn next_split(terms: &[&Term], splits: &Splits) -> Option<(u32, Vec<(u32, u32)>)> {
    let mut vars = Vec::new();
    terms.iter().for_each(|t| stuck_on(t, &mut vars));
    let i = splits.iter().position(|(x, n)| *n > 0 && vars.contains(x))?;
    let mut left = splits.to_vec();
    left[i].1 -= 1;
    Some((splits[i].0, left))
}

/// A finished proof.
pub struct Proof {
    pub program: Vec<Command>,
    fns: Vec<Option<u32>>,
}

impl Proof {
    /// Translates a function number from before `finish`. Returns `None`
    /// for a function that was removed or never defined.
    pub fn function(&self, f: u32) -> Option<u32> {
        self.fns.get(f as usize).copied().flatten()
    }
}

/// A command's encoding, to look it up by.
fn key(cmd: &Command) -> Vec<u8> {
    pack(&encode(std::slice::from_ref(cmd)))
}

/// A proof in progress.
pub struct Prover {
    checker: Checker,
    program: Vec<Command>,
    fns: u32,
    thms: u32,
    /// Rewriting rules, used left to right after normalizing.
    rules: Vec<Thm>,
    /// What each command so far made, by its encoding, and the first theorem
    /// with each statement, so that nothing is defined or proved twice.
    functions: HashMap<Vec<u8>, u32>,
    theorems: HashMap<Vec<u8>, Thm>,
    statements: HashMap<Vec<u8>, Thm>,
    /// How to split, once it is set up.
    cases: Option<Cases>,
    /// Calls to split on as a whole. See `split_on`.
    conditions: Option<fn(&Tail) -> bool>,
}

/// What a proof by cases needs.
#[derive(Clone)]
struct Cases {
    /// The functions `and` and `equal`.
    and: u32,
    equal: u32,
    /// `keep x p` is p, whatever x is, and `keep v0 1 = 1`.
    keep: u32,
    kept: Thm,
    /// `and (equal v0 v1) v0 = and (equal v0 v1) v1`.
    replace: Thm,
}

impl Prover {
    /// Starts a proof with some definitions.
    pub fn new(program: Vec<Command>) -> Prover {
        let mut p = Prover {
            checker: Checker::default(),
            program: Vec::new(),
            fns: 0,
            thms: 0,
            rules: Vec::new(),
            functions: HashMap::new(),
            theorems: HashMap::new(),
            statements: HashMap::new(),
            cases: None,
            conditions: None,
        };
        for cmd in program {
            let Command::Define(bodies) = cmd else { panic!("not a definition") };
            p.command(Command::Define(bodies));
            p.fns += 1;
        }
        p
    }

    fn command(&mut self, cmd: Command) {
        if let Err(e) = self.checker.run(&cmd) {
            panic!("{e}\n{}", spell(&cmd));
        }
        self.program.push(cmd);
    }

    fn theorem(&mut self, cmd: Command) -> Thm {
        let name = key(&cmd);
        if let Some(t) = self.theorems.get(&name) {
            return t.clone();
        }
        self.command(cmd);
        let n = self.thms;
        self.thms += 1;
        let (l, r) = self.checker.statement(Eqn::Thm(n)).unwrap();
        let statement = Command::Qed(Eqn::Thm(0), l, r);
        let stated = key(&statement);
        let Command::Qed(_, l, r) = statement else { unreachable!() };
        let new = || Thm { n, l: Rc::new(l), r: Rc::new(r) };
        let t = self.statements.entry(stated).or_insert_with(new).clone();
        self.theorems.insert(name, t.clone());
        t
    }

    /// Defines a function, whose bodies may call it by the number given.
    pub fn define(&mut self, bodies: impl FnOnce(u32) -> [Term; 3]) -> u32 {
        let f = self.fns;
        let cmd = Command::Define(bodies(f));
        let name = key(&cmd);
        *self.functions.entry(name).or_insert_with(|| {
            if let Err(e) = self.checker.run(&cmd) {
                panic!("{e}\n{}", spell(&cmd));
            }
            self.program.push(cmd);
            self.fns += 1;
            f
        })
    }

    /// Defines `f x p` by a table from the leading bits of `x`. In each
    /// row's term, `v0` is what follows those bits. No row is a prefix of another.
    pub fn table(&mut self, rows: &[(String, Term)], default: &Term) -> u32 {
        let steps = ['0', '1'].map(|b| {
            let below: Vec<(String, Term)> = rows
                .iter()
                .filter_map(|(k, t)| k.strip_prefix(b).map(|k| (k.to_string(), t.clone())))
                .collect();
            match &below[..] {
                [] => default.clone(),
                [(k, t)] if k.is_empty() => t.clone(),
                _ => {
                    assert!(below.iter().all(|(k, _)| !k.is_empty()), "overlapping rows");
                    let f = self.table(&below, default);
                    call(f, &V0, &V1)
                }
            }
        });
        let [s0, s1] = steps;
        self.define(|_| [default.clone(), s0, s1])
    }

    /// States `t` in the proof, for a reader to find.
    pub fn qed(&mut self, t: &Thm) {
        self.command(Command::Qed(Eqn::Thm(t.n), (*t.l).clone(), (*t.r).clone()));
    }

    fn rewrite(&mut self, fact: Fact, path: Vec<Step>, by: Option<u32>) -> Thm {
        self.theorem(Command::Rewrite(fact, path, by.map(Eqn::Thm)))
    }

    /// From `l = c`, where c has `t.l` at `path`, `l = c'` with `t.r` there.
    fn then(&mut self, lc: &Thm, path: &[Step], t: &Thm) -> Thm {
        let path = [&[Step::B], path].concat();
        self.rewrite(Fact::Eqn(Eqn::Thm(lc.n)), path, Some(t.n))
    }

    /// From `l = r`, `r = l`.
    pub fn sym(&mut self, t: &Thm) -> Thm {
        self.rewrite(Fact::Term((*t.l).clone()), vec![Step::A], Some(t.n))
    }

    /// From `a = b` and `b = c`, `a = c`.
    pub fn trans(&mut self, ab: &Thm, bc: &Thm) -> Thm {
        assert!(ab.r == bc.l, "{}\nis not\n{}", show(&ab.r), show(&bc.l));
        self.rewrite(Fact::Eqn(Eqn::Thm(ab.n)), vec![Step::B], Some(bc.n))
    }

    /// An instance of `t`.
    pub fn inst(&mut self, t: &Thm, s: &[(u32, Term)]) -> Thm {
        let new = self.rewrite(Fact::Term(subst(&t.l, s)), vec![Step::B], Some(t.n));
        assert_eq!(*new.r, subst(&t.r, s), "an instance needs every variable on the left");
        new
    }

    /// `t = s`, where `s` is `t` normalized and rewritten with the rules.
    pub fn simp(&mut self, t: &Term) -> Thm {
        let mut thm = self.rewrite(Fact::Term(t.clone()), vec![Step::B], None);
        for i in 0.. {
            assert!(i < 400, "endless rewriting:\n{t:?}\nto {:?}", thm.r);
            let rules: Vec<&Thm> = self.rules.iter().collect();
            let mut path = vec![Step::B];
            let Some(rule) = find(&thm.r, &rules, &mut path) else { break };
            thm = self.rewrite(Fact::Eqn(Eqn::Thm(thm.n)), path, Some(rule));
            thm = self.rewrite(Fact::Eqn(Eqn::Thm(thm.n)), vec![Step::B], None);
        }
        thm
    }

    /// Proves `l = r` by simplifying both sides and splitting on the first
    /// characters of the variables that block them, as `splits` allows.
    pub fn prove(&mut self, l: &Term, r: &Term, splits: &Splits) -> Thm {
        match self.try_prove(l, r, splits) {
            Ok(t) => t,
            Err(e) => panic!("cannot prove {}\n = {}\n{e}", show(l), show(r)),
        }
    }

    fn try_prove(&mut self, l: &Term, r: &Term, splits: &Splits) -> Result<Thm, String> {
        let (a, b) = (self.simp(l), self.simp(r));
        if a.r == b.r {
            let b = self.sym(&b);
            return Ok(self.trans(&a, &b));
        }
        let Some(cases) = self.cases.clone() else {
            return self.split_by_definition(l, r, splits);
        };
        let same = self.same_by_cases(&cases, l, r, splits)?;
        // From `equal l r = 1`, `l = r`: replace l under that condition.
        let equal: &Term = &same.l;
        let [on_l, on_r] = [l, r].map(|side| {
            let whole = call(cases.and, equal, side);
            let t = self.rewrite(Fact::Term(whole), vec![Step::B, Step::A], Some(same.n));
            let and1 = Some(Eqn::Fn(cases.and, Case::One));
            self.theorem(Command::Rewrite(Fact::Eqn(Eqn::Thm(t.n)), vec![Step::B], and1))
        });
        let replace = self.inst(&cases.replace, &[(0, l.clone()), (1, r.clone())]);
        let t = self.join(&on_l, &replace);
        Ok(self.trans(&t, &on_r))
    }

    /// From now on, split on whether calls that `is` holds for are empty, rather
    /// than on the variables in them. This is for conditions that depend on
    /// many bits, where only the outcome matters.
    pub fn split_on(&mut self, is: fn(&Tail) -> bool) {
        self.conditions = Some(is);
    }

    /// Proves `equal l r = 1` for the first such call in it, if there is one:
    /// for any string x in its place, by cases on x.
    fn same_by_condition(
        &mut self,
        cases: &Cases,
        [l, r]: [&Term; 2],
        splits: &Splits,
    ) -> Option<Result<Thm, String>> {
        let is = self.conditions?;
        let mut calls = [l, r].into_iter().flat_map(Term::atoms).map(|t| &t.tail);
        let condition = calls.find(|t| matches!(t, Tail::Call(..)) && is(t))?;
        let condition = Term { bits: Vec::new(), tail: condition.clone() };
        let vars = [l, r].into_iter().flat_map(Term::atoms).filter_map(|t| match t.tail {
            Tail::Var(x) => Some(x + 1),
            _ => None,
        });
        let x = vars.max().unwrap_or(0);
        let [l, r] = [l, r].map(|side| replace_all(side, &condition, x));
        let splits = [&[(x, 1)], splits].concat();
        let t = self.same_by_cases(cases, &l, &r, &splits);
        Some(t.map(|t| self.inst(&t, &[(x, condition)])))
    }

    /// Proves `equal l r = 1`, splitting on variables as `splits` allows.
    fn same_by_cases(
        &mut self,
        cases: &Cases,
        l: &Term,
        r: &Term,
        splits: &Splits,
    ) -> Result<Thm, String> {
        let equal = call(cases.equal, l, r);
        let t = self.simp(&equal);
        if *t.r == lit("1", &E) {
            return Ok(t);
        }
        if let Tail::Call(f, a, b) = &t.r.tail {
            if *f == cases.equal {
                if let Some(same) = self.same_by_condition(cases, [a, b], splits) {
                    return same.map(|same| self.trans(&t, &same));
                }
            }
        }
        let (x, left) = next_split(&[&t.r], splits)
            .ok_or_else(|| format!("stuck at\n  {}", show(&t.r)))?;
        // An induction is on v0, so swap x with it.
        if x != 0 {
            let swap = [(0, Term::var(x)), (x, V0)];
            let swapped: Vec<_> = splits
                .iter()
                .map(|(y, n)| (if *y == x { 0 } else if *y == 0 { x } else { *y }, *n))
                .collect();
            let [l, r] = [l, r].map(|side| subst(side, &swap));
            let t = self.same_by_cases(cases, &l, &r, &swapped)?;
            return Ok(self.inst(&t, &swap));
        }
        let mut facts = Vec::new();
        for shape in [E, lit("0", &V0), lit("1", &V0)] {
            let s = [(0, shape.clone())];
            let fact = self.same_by_cases(cases, &subst(l, &s), &subst(r, &s), &left);
            let fact = fact.map_err(|e| format!("when v0 is {}: {e}", show(&shape)))?;
            facts.push(Fact::Eqn(Eqn::Thm(fact.n)));
        }
        let t = self.induct_with(cases.keep, &lit("1", &E), &equal, facts.try_into().unwrap());
        let t = self.sym(&t);
        Ok(self.then(&t, &[], &cases.kept))
    }

    /// `and (equal v0 v1) v0 = and (equal v0 v1) v1`, once cases are set up.
    pub fn replace(&self) -> Thm {
        self.cases.as_ref().expect("cases are set up").replace.clone()
    }

    /// Sets up proofs by cases, which prove `l = r` as `equal l r = 1`.
    ///
    /// `and` and `equal` are functions: `and a b` is b if a is nonempty, and
    /// otherwise empty, and `equal a b` is 1 if a and b are the same, and
    /// otherwise empty. This needs the rule `equal v0 v0 = 1`, and `replace`,
    /// which says `and (equal v0 v1) v0 = and (equal v0 v1) v1`.
    ///
    /// Until this is called, every split defines a function of its own, and
    /// works only for terms with no variables but v0 and v1. That is enough
    /// to prove what this needs.
    pub fn use_cases(&mut self, and: u32, equal: u32, replace: Thm) {
        let keep = self.define(|_| [V1, V1, V1]);
        let kept = self.induct(keep, &lit("1", &E), &lit("1", &E), &[]);
        self.cases = Some(Cases { and, equal, keep, kept, replace });
    }

    /// Proves `l = r` by cases on a variable that blocks them, using a
    /// function defined to have r's three cases, which equals both l and r.
    fn split_by_definition(
        &mut self,
        l: &Term,
        r: &Term,
        splits: &Splits,
    ) -> Result<Thm, String> {
        let (a, b) = (self.simp(l), self.simp(r));
        let (x, left) = next_split(&[&a.r, &b.r], splits)
            .ok_or_else(|| format!("stuck at\n  {}\n  {}", show(&a.r), show(&b.r)))?;
        if x == 1 {
            let swap = [(0, V1), (1, V0)];
            let swapped: Vec<_> = splits.iter().map(|(x, n)| (1 - x, *n)).collect();
            let t = self.try_prove(&subst(l, &swap), &subst(r, &swap), &swapped)?;
            return Ok(self.inst(&t, &swap));
        }
        let shapes = [E, lit("0", &V0), lit("1", &V0)];
        let mut facts = Vec::new();
        for shape in &shapes {
            let s = [(0, shape.clone())];
            let fact = self.try_prove(&subst(l, &s), &subst(r, &s), &left)?;
            facts.push(Fact::Eqn(Eqn::Thm(fact.n)));
        }
        let cases = shapes.map(|shape| subst(r, &[(0, shape)]));
        let k = self.define(|_| cases.clone());
        let is_l = self.induct_with(k, &V1, l, facts.try_into().unwrap());
        let is_r = self.induct_with(k, &V1, r, cases.map(Fact::Term));
        Ok(self.join(&is_l, &is_r))
    }

    fn induct_with(&mut self, f: u32, p: &Term, t: &Term, facts: [Fact; 3]) -> Thm {
        self.theorem(Command::Induct(f, p.clone(), t.clone(), facts))
    }

    /// From `c = a` and `c = b`, `a = b`.
    pub fn join(&mut self, ca: &Thm, cb: &Thm) -> Thm {
        let ac = self.sym(ca);
        self.trans(&ac, cb)
    }

    /// Proves `f v0 p = t` by induction, with `splits` allowed in each case.
    pub fn induct(&mut self, f: u32, p: &Term, t: &Term, splits: &Splits) -> Thm {
        let Command::Define(bodies) = self.definition(f) else { unreachable!() };
        let shapes = [E, lit("0", &V0), lit("1", &V0)];
        let facts = std::array::from_fn(|i| {
            let l = subst(t, &[(0, shapes[i].clone())]);
            let r = hypothesis(f, p, t, &bodies[i]);
            match self.try_prove(&l, &r, splits) {
                Ok(fact) => Fact::Eqn(Eqn::Thm(fact.n)),
                Err(e) => panic!("induction f{f}, {}, case {i}: {e}", show(t)),
            }
        });
        self.induct_with(f, p, t, facts)
    }

    /// Proves `l = r` by showing that both follow `f`'s recursion.
    pub fn both(&mut self, f: u32, p: &Term, l: &Term, r: &Term, splits: &Splits) -> Thm {
        let is_l = self.induct(f, p, l, splits);
        let is_r = self.induct(f, p, r, splits);
        self.join(&is_l, &is_r)
    }

    fn definition(&self, f: u32) -> Command {
        let defines = self.program.iter().filter(|c| matches!(c, Command::Define(_)));
        defines.skip(f as usize).next().unwrap().clone()
    }

    /// From `l = r`, `c[l] = c[r]`, where `c` marks the places with `v9`.
    pub fn within(&mut self, c: &Term, t: &Thm) -> Thm {
        let mut fact = Fact::Term(subst(c, &[(9, (*t.l).clone())]));
        let mut new = None;
        for path in holes(c, &[Step::B]) {
            let thm = self.rewrite(fact, path, Some(t.n));
            fact = Fact::Eqn(Eqn::Thm(thm.n));
            new = Some(thm);
        }
        new.expect("a marked place")
    }

    /// Simplifies both sides of `t`.
    pub fn simplify(&mut self, t: &Thm) -> Thm {
        let (l, r) = (self.simp(&t.l), self.simp(&t.r));
        let lt = self.join(&l, t);
        self.trans(&lt, &r)
    }

    /// Keep the definitions and theorems made by `body`, but discard
    /// any simplification rules it adds, and conditions to split on, when it
    /// returns.
    pub fn with_local_rules<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        let (count, conditions) = (self.rules.len(), self.conditions);
        let result = body(self);
        self.rules.truncate(count);
        self.conditions = conditions;
        result
    }

    /// Uses `t` as a rewriting rule from now on.
    /// The left side must be a call with no leading bits, since `simp`
    /// searches for rules at calls after descending through the bits.
    #[track_caller]
    pub fn rule(&mut self, t: Thm) {
        assert!(
            t.l.bits.is_empty() && matches!(&t.l.tail, Tail::Call(..)),
            "a rule must start with a call without leading bits: {}",
            show(&t.l)
        );
        self.rules.push(t);
    }

    /// Uses `t` as a rule from right to left.
    pub fn rule_back(&mut self, t: &Thm) {
        let t = self.sym(t);
        self.rule(t);
    }

    /// `prove`, then `rule`.
    pub fn prove_rule(&mut self, l: &Term, r: &Term, splits: &Splits) {
        let t = self.prove(l, r, splits);
        self.rule(t);
    }

    /// `both`, then `rule`.
    pub fn both_rule(&mut self, f: u32, p: &Term, l: &Term, r: &Term, splits: &Splits) {
        let t = self.both(f, p, l, r, splits);
        self.rule(t);
    }

    /// The proof, without the definitions from `f{keep}` on, and the theorems,
    /// that none of its `qed`s need. The rest are numbered again, in order.
    pub fn finish(self, keep: usize) -> Proof {
        let (mut fns, mut thms) = (Vec::new(), Vec::new()); // where each is made
        let mut needed = vec![false; self.program.len()];
        for (i, cmd) in self.program.iter().enumerate() {
            match cmd {
                Command::Define(_) => fns.push(i),
                Command::Rewrite(..) | Command::Induct(..) => thms.push(i),
                Command::Qed(..) => needed[i] = true,
            }
        }
        fns.iter().take(keep).for_each(|i| needed[*i] = true);
        for i in (0..self.program.len()).rev() {
            if needed[i] {
                renumber(&self.program[i], &mut |name| match name {
                    Name::Fn(f) => {
                        needed[fns[f as usize]] = true;
                        f
                    }
                    Name::Thm(n) => {
                        needed[thms[n as usize]] = true;
                        n
                    }
                });
            }
        }
        // Assign numbers only to surviving definitions and theorems.
        let numbers = |all: &[usize]| -> Vec<Option<u32>> {
            let mut next = 0;
            all.iter().map(|&i| needed[i].then(|| {
                let number = next;
                next += 1;
                number
            })).collect()
        };
        let (fns, thms) = (numbers(&fns), numbers(&thms));
        let kept = self.program.iter().zip(&needed).filter(|(_, needed)| **needed);
        let program = kept.map(|(cmd, _)| {
            renumber(cmd, &mut |name| match name {
                Name::Fn(f) => fns[f as usize].expect("referenced function was kept"),
                Name::Thm(n) => thms[n as usize].expect("referenced theorem was kept"),
            })
        });
        Proof { program: program.collect(), fns }
    }

    /// From `1.l = 1.r`, `l = r`. `tail` is the function that drops a bit.
    pub fn unprefix(&mut self, tail: u32, t: &Thm) -> Thm {
        let start = call(tail, &t.l, &E);
        let a = self.rewrite(Fact::Term(start), vec![Step::B, Step::A], Some(t.n));
        let b = self.rewrite(Fact::Eqn(Eqn::Thm(a.n)), vec![Step::B], None);
        self.rewrite(Fact::Eqn(Eqn::Thm(b.n)), vec![Step::A], None)
    }
}

/// Something a command mentions by number.
enum Name {
    Fn(u32),
    Thm(u32),
}

/// `cmd`, with the number of everything it mentions replaced.
fn renumber(cmd: &Command, new: &mut impl FnMut(Name) -> u32) -> Command {
    fn term(t: &Term, new: &mut impl FnMut(Name) -> u32) -> Term {
        let tail = match &t.tail {
            Tail::Call(f, a, b) => {
                let f = new(Name::Fn(*f));
                Term::call(f, term(a, new), term(b, new))
            }
            tail => Term { bits: Vec::new(), tail: tail.clone() },
        };
        tail.after(t.bits.clone())
    }
    fn eqn(e: Eqn, new: &mut impl FnMut(Name) -> u32) -> Eqn {
        match e {
            Eqn::Fn(f, case) => Eqn::Fn(new(Name::Fn(f)), case),
            Eqn::Thm(n) => Eqn::Thm(new(Name::Thm(n))),
        }
    }
    fn fact(f: &Fact, new: &mut impl FnMut(Name) -> u32) -> Fact {
        match f {
            Fact::Term(t) => Fact::Term(term(t, new)),
            Fact::Eqn(e) => Fact::Eqn(eqn(*e, new)),
        }
    }
    match cmd {
        Command::Define(bodies) => Command::Define(bodies.each_ref().map(|t| term(t, new))),
        Command::Rewrite(f, path, by) => {
            Command::Rewrite(fact(f, new), path.clone(), by.map(|e| eqn(e, new)))
        }
        Command::Induct(f, p, t, facts) => {
            let f = new(Name::Fn(*f));
            let facts = facts.each_ref().map(|f| fact(f, new));
            Command::Induct(f, term(p, new), term(t, new), facts)
        }
        Command::Qed(e, l, r) => Command::Qed(eqn(*e, new), term(l, new), term(r, new)),
    }
}

/// What `induct` requires a step body of `f` to become.
fn hypothesis(f: u32, p: &Term, t: &Term, body: &Term) -> Term {
    let go = |u: &Term| hypothesis(f, p, t, u);
    let tail = match &body.tail {
        Tail::Call(g, _, q) if *g == f && *p == V1 => subst(t, &[(1, go(q))]),
        Tail::Call(g, ..) if *g == f => t.clone(),
        Tail::Call(g, a, b) => Term::call(*g, go(a), go(b)),
        Tail::Var(1) => p.clone(),
        Tail::Var(x) => Term::var(*x),
        Tail::E => E,
    };
    tail.after(body.bits.clone())
}

/// A command in canonical ASCII.
fn spell(cmd: &Command) -> String {
    let program = encode(std::slice::from_ref(cmd));
    bloop_ascii::spell(&program).expect("a command is a well-formed program")
}

/// `t` in canonical ASCII.
pub fn show(t: &Term) -> String {
    let text = spell(&Command::Define([t.clone(), E, E]));
    text.strip_prefix("define ").unwrap().strip_suffix(" e e\n").unwrap().to_string()
}
