//! Validating and checking commands against the table of facts.

use crate::decode::error;
use crate::eval::{Def, Memo, normalize};
use crate::store::{Check, Id, Moved, Store, Subst};
use crate::table::Key;
use crate::{Case, Command, Eqn, Fact, Result, Step, Term, decode, unpad};
#[cfg(verus_only)]
use crate::{
    eval::{defs_ok, functions, same_functions},
    language::{self, all_true}, proof,
    rules::{self, State, lookup, says},
    soundness, unfolding,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

/// Collections wait until the store has at least this many entries, except in
/// debug builds, so that every test exercises them.
const MIN_COLLECTION: usize = if cfg!(debug_assertions) { 0 } else { 1 << 16 };

verus! {

/// The functions defined and the theorems derived so far, whose terms are
/// all in one store.
pub struct Checker {
    store: Store,
    /// Each function's `[base, step0, step1]`.
    defs: Vec<Def>,
    /// The two sides of each theorem, or `None` if it has been forgotten.
    theorems: Vec<Option<(Id, Id)>>,
    /// Calls already unfolded: a cache, with no effect on what is accepted.
    memo: Memo,
    /// How many entries the store had after the last collection.
    kept: usize,
    /// What is known by the rules.
    #[cfg(verus_only)]
    known: Ghost<State>,
}

/// Whether it's time for a collection, which only affects speed and memory.
#[verifier::external_body]
fn is_large(store: &Store, kept: usize) -> bool {
    store.len() >= MIN_COLLECTION.max(2 * kept)
}

/// The terms that a collection has to keep. If one were missing here, it would
/// be missed later, and the program would stop.
#[verifier::external_body]
fn roots(defs: &Vec<Def>, theorems: &Vec<Option<(Id, Id)>>, memo: &Memo) -> Vec<Id> {
    let theorems = theorems.iter().flatten().flat_map(|(lhs, rhs)| [*lhs, *rhs]);
    theorems.chain(defs.iter().flatten().copied()).chain(memo.leaps.roots()).collect()
}

#[verifier::external_body]
fn lost_a_term() -> ! {
    panic!("a collection keeps what is in use")
}

fn moved_to(moved: &Moved, t: Id) -> (u: Id)
    ensures forall|before: Store, now: Store| #[trigger] moved.ok(before, now) && before.has(t)
        ==> now.has(u) && now.at(u) == before.at(t),
{
    match moved.get(t) {
        Some(u) => u,
        None => lost_a_term(),
    }
}

/// Whether two ids are an equation that is known, and only call functions that
/// there are.
spec fn states(store: Store, count: nat, sides: (Id, Id), eqn: rules::Equation) -> bool {
    let (l, r) = sides;
    &&& store.has(l) && store.has(r)
    &&& store.at(l) == eqn.l && store.at(r) == eqn.r
    &&& rules::valid_term(eqn.l, count) && rules::valid_term(eqn.r, count)
}

impl Checker {
    /// What is known by the rules.
    pub closed spec fn state(self) -> State {
        self.known@
    }

    /// Whether this has what is known, but for theorems that it has forgotten.
    pub closed spec fn ok(self) -> bool {
        &&& self.store.ok()
        &&& soundness::good(self.known@)
        &&& self.defs@.len() < u32::MAX
        &&& defs_ok(self.store, self.defs@)
        &&& self.known@.functions == functions(self.store, self.defs@)
        &&& self.memo.ok(self.store, self.known@.functions)
        &&& self.theorems@.len() == self.known@.theorems.len()
        &&& forall|n: int| 0 <= n < self.theorems@.len() ==> #[trigger] self.theorem_ok(n)
    }

    spec fn theorem_ok(self, n: int) -> bool {
        self.theorems@[n] matches Some(sides)
            ==> states(self.store, self.defs@.len(), sides, self.known@.theorems[n])
    }

    pub proof fn has_valid_functions(self)
        requires self.ok(),
        ensures soundness::valid_functions(self.state().functions),
    {
    }

    pub fn new() -> (c: Checker)
        ensures
            c.ok(),
            c.state() == (State { functions: seq![], theorems: seq![] }),
    {
        let c = Checker {
            store: Store::new(),
            defs: Vec::new(),
            theorems: Vec::new(),
            memo: Memo::new(),
            kept: 0,
            #[cfg(verus_only)]
            known: Ghost(State { functions: seq![], theorems: seq![] }),
        };
        proof { assert(functions(c.store, c.defs@) =~= c.known@.functions); }
        c
    }

    /// Whether only the store grew, and what is remembered.
    spec fn grew(self, before: Checker) -> bool {
        &&& self.store.ok()
        &&& self.store.grew(before.store)
        &&& self.defs == before.defs
        &&& self.theorems == before.theorems
        &&& self.known == before.known
        &&& self.memo.ok(self.store, self.known@.functions)
    }

    proof fn grew_ok(self, before: Checker)
        requires before.ok(), self.grew(before),
        ensures self.ok(),
    {
        same_functions(before.store, self.store, self.defs@);
        assert forall|n: int| 0 <= n < self.theorems@.len() implies #[trigger] self.theorem_ok(n) by {
            assert(before.theorem_ok(n));
            if let Some((l, r)) = self.theorems@[n] {
                self.store.still(before.store, l);
                self.store.still(before.store, r);
            }
        }
    }

    proof fn grew_twice(self, middle: Checker, before: Checker)
        requires self.grew(middle), middle.grew(before),
        ensures self.grew(before),
    {
        self.store.grew_twice(middle.store, before.store);
    }

    /// Validates and checks one command, adding the fact it makes, if any.
    pub fn run(&mut self, cmd: &Command) -> (r: Result<()>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            r is Ok ==> rules::allowed(old(self).state(), proof::command(*cmd), final(self).state()),
    {
        let sides = match cmd {
            Command::Define(bodies) => return self.define(bodies),
            Command::Qed(eqn, lhs, rhs) => return self.qed(*eqn, lhs, rhs),
            Command::Rewrite(fact, path, eqn) => self.rewrite(fact, path, *eqn)?,
            Command::Induct(f, p, t, facts) => self.induct(*f, p, t, facts)?,
        };
        let ghost middle = *self;
        self.theorems.push(Some(sides));
        proof {
            let eqn = rules::Equation { l: self.store.at(sides.0), r: self.store.at(sides.1) };
            self.known@ = rules::adding(middle.known@, eqn);
            soundness::allowed_good(old(self).known@, proof::command(*cmd), self.known@);
            assert forall|n: int| 0 <= n < self.theorems@.len() implies #[trigger] self.theorem_ok(n) by {
                if n < middle.theorems@.len() { assert(middle.theorem_ok(n)); }
            }
        }
        Ok(())
    }

    /// Forgets theorem `tN`, which no later command may cite.
    pub(crate) fn forget(&mut self, n: u32)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).state() == old(self).state(),
    {
        if (n as usize) < self.theorems.len() {
            let ghost before = *self;
            self.theorems[n as usize] = None;
            proof {
                assert forall|k: int| 0 <= k < self.theorems@.len() implies #[trigger] self.theorem_ok(k) by {
                    assert(before.theorem_ok(k));
                }
            }
        }
        self.tidy();
    }

    /// The normal form of a term, which may use the functions defined so far.
    /// This proves nothing, and is for running functions. It fails if that takes
    /// more steps than a limit, if there is one.
    pub fn normalize(&mut self, t: &Term, limit: Option<usize>) -> (r: Result<Term>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).state() == old(self).state(),
            r matches Ok(v) ==> rules::normal_form(
                old(self).state().functions, proof::term(*t), proof::term(v)),
    {
        let t = self.term(t)?;
        let ghost before = *self;
        let v = normalize(&mut self.store, &self.defs, &mut self.memo, t, limit);
        proof { self.grew_ok(before); }
        let v = match v {
            Some(v) => Ok(self.store.term(v)),
            None => Err(error("this takes too long to work out")),
        };
        self.tidy();
        v
    }

    /// Drops the terms no longer in use once they may be half of the store,
    /// and remembered normal forms once there are many.
    fn tidy(&mut self)
        requires old(self).ok(),
        ensures final(self).ok(), final(self).state() == old(self).state(),
    {
        let ghost first = *self;
        self.memo.limit();
        proof { self.store.grew_nothing(); self.grew_ok(first); }
        if !is_large(&self.store, self.kept) {
            return;
        }
        let roots = roots(&self.defs, &self.theorems, &self.memo);
        let ghost before = *self;
        let moved = self.store.collect(&roots);
        let count = self.defs.len();
        let mut i = 0;
        while i < count
            invariant
                i <= count, count == self.defs@.len(), before.ok(), moved.ok(before.store, self.store),
                self.store.ok(), self.memo == before.memo, self.known == before.known,
                self.theorems == before.theorems, self.defs@.len() == before.defs@.len(),
                forall|k: int, b: int| #![trigger self.defs@[k][b]] i <= k < count && 0 <= b < 3
                    ==> self.defs@[k][b] == before.defs@[k][b],
                forall|k: int, b: int| #![trigger self.defs@[k][b]] 0 <= k < i && 0 <= b < 3
                    ==> self.store.has(self.defs@[k][b])
                        && self.store.at(self.defs@[k][b]) == before.store.at(before.defs@[k][b]),
            decreases count - i,
        {
            let d = self.defs[i];
            proof {
                let was = before.defs@[i as int];
                assert(d[0] == was[0] && d[1] == was[1] && d[2] == was[2]);
            }
            self.defs[i] = [moved_to(&moved, d[0]), moved_to(&moved, d[1]), moved_to(&moved, d[2])];
            i += 1;
        }
        proof {
            assert forall|n: int| 0 <= n < count implies {
                let d = #[trigger] self.defs@[n];
                self.store.has(d[0]) && self.store.has(d[1]) && self.store.has(d[2])
            } by {
                assert(self.store.has(self.defs@[n][0]) && self.store.has(self.defs@[n][1])
                    && self.store.has(self.defs@[n][2]));
            }
            assert forall|n: int| 0 <= n < count implies
                #[trigger] functions(self.store, self.defs@)[n] == functions(before.store, before.defs@)[n] by {
                assert(self.store.at(self.defs@[n][0]) == before.store.at(before.defs@[n][0]));
                assert(self.store.at(self.defs@[n][1]) == before.store.at(before.defs@[n][1]));
                assert(self.store.at(self.defs@[n][2]) == before.store.at(before.defs@[n][2]));
            }
            assert(functions(self.store, self.defs@) =~= functions(before.store, before.defs@));
        }
        let count = self.theorems.len();
        let mut i = 0;
        while i < count
            invariant
                i <= count, count == self.theorems@.len(), before.ok(), moved.ok(before.store, self.store),
                self.store.ok(), self.memo == before.memo, self.known == before.known,
                self.defs@.len() == before.defs@.len(), defs_ok(self.store, self.defs@),
                functions(self.store, self.defs@) == functions(before.store, before.defs@),
                self.theorems@.len() == before.theorems@.len(),
                forall|k: int| i <= k < count ==> self.theorems@[k] == before.theorems@[k],
                forall|k: int| 0 <= k < i ==> #[trigger] self.theorem_ok(k),
            decreases count - i,
        {
            proof { assert(before.theorem_ok(i as int)); }
            let ghost middle = *self;
            if let Some((l, r)) = self.theorems[i] {
                self.theorems[i] = Some((moved_to(&moved, l), moved_to(&moved, r)));
            }
            proof {
                assert forall|k: int| 0 <= k < i + 1 implies #[trigger] self.theorem_ok(k) by {
                    if k < i { assert(middle.theorem_ok(k)); }
                }
            }
            i += 1;
        }
        let ghost there = *self;
        proof { before.memo.ok_tables(before.store, before.known@.functions); }
        self.memo.update(&moved);
        self.kept = self.store.len();
        proof {
            assert(before.memo.ok(before.store, before.known@.functions));
            assert(moved.ok(before.store, self.store));
            assert(self.memo.ok(self.store, self.known@.functions));
            assert forall|n: int| 0 <= n < self.theorems@.len() implies #[trigger] self.theorem_ok(n) by {
                assert(there.theorem_ok(n));
            }
        }
    }

    fn define(&mut self, bodies: &[Term; 3]) -> (r: Result<()>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            r is Ok ==> rules::allowed(old(self).state(), language::Command::Define(
                proof::term(bodies[0]), proof::term(bodies[1]), proof::term(bodies[2]),
            ), final(self).state()),
    {
        let ghost first = *self;
        if self.defs.len() >= u32::MAX as usize - 1 {
            return Err(error("define: too many functions"));
        }
        let n = self.defs.len() as u32;
        let base = self.added(&bodies[0]);
        let ghost one = *self;
        let step0 = self.added(&bodies[1]);
        let ghost two = *self;
        let step1 = self.added(&bodies[2]);
        proof {
            two.store.still(one.store, base);
            self.store.still(two.store, base);
            self.store.still(two.store, step0);
        }
        if !self.store.passes(base, Check::Base(n)) {
            return Err(error("define: base may use only v1 and earlier functions"));
        }
        if !self.store.passes(step0, Check::Step(n)) || !self.store.passes(step1, Check::Step(n)) {
            return Err(error("define: a step may use only v0, v1, earlier functions, and guarded recursive calls"));
        }
        let ghost before = *self;
        self.defs.push([base, step0, step1]);
        proof {
            let d = language::Definition {
                base: self.store.at(base), step0: self.store.at(step0), step1: self.store.at(step1),
            };
            let (fs, more) = (before.known@.functions, before.known@.functions.push(d));
            self.known@.functions = more;
            assert(functions(self.store, self.defs@) =~= more);
            assert(more.take(fs.len() as int) =~= fs);
            assert forall|k: int| 0 <= k < more.len()
                implies rules::valid_definition(#[trigger] more[k], k as nat) by {
                if k < fs.len() { assert(rules::valid_definition(fs[k], k as nat)); }
            }
            self.memo.with_more(self.store, fs, more);
            soundness::allowed_good(before.known@, language::Command::Define(d.base, d.step0, d.step1), self.known@);
            assert forall|k: int| 0 <= k < self.theorems@.len() implies #[trigger] self.theorem_ok(k) by {
                assert(before.theorem_ok(k));
                if self.theorems@[k] is Some {
                    let eqn = self.known@.theorems[k];
                    soundness::more_functions(eqn.l, fs.len(), more.len());
                    soundness::more_functions(eqn.r, fs.len(), more.len());
                }
            }
        }
        Ok(())
    }

    /// Adds a term to the store.
    fn added(&mut self, t: &Term) -> (r: Id)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)), final(self).store.has(r),
            final(self).store.at(r) == proof::term(*t),
    {
        let ghost before = *self;
        let t = self.store.add(t);
        proof {
            self.memo.still(before.store, self.store, self.known@.functions);
            self.grew_ok(before);
        }
        t
    }

    /// Adds a term to the store, validating that its functions are all defined.
    fn term(&mut self, t: &Term) -> (r: Result<Id>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)),
            r matches Ok(r) ==> final(self).store.has(r) && final(self).store.at(r) == proof::term(*t)
                && rules::valid_term(proof::term(*t), final(self).defs@.len()),
    {
        let t = self.added(t);
        let count = self.store.fns(t);
        if count > self.defs.len() as u64 {
            return Err(error("call of an undefined function"));
        }
        proof { soundness::more_functions(self.store.at(t), count as nat, self.defs@.len()); }
        Ok(t)
    }

    fn equation(&mut self, eqn: Eqn) -> (r: Result<(Id, Id)>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)),
            r matches Ok(sides) ==> lookup(final(self).known@, proof::eqn(eqn)) is Some
                && states(final(self).store, final(self).defs@.len(), sides,
                    lookup(final(self).known@, proof::eqn(eqn)).unwrap()),
    {
        proof { self.store.grew_nothing(); }
        let ghost first = *self;
        match eqn {
            Eqn::Fn(f, case) => {
                if f as usize >= self.defs.len() {
                    return Err(error("equation of an undefined function"));
                }
                let def = self.defs[f as usize];
                let v0 = self.store.var(0);
                let ghost one = *self;
                let v1 = self.store.var(1);
                let ghost two = *self;
                let (arg, body) = match case {
                    Case::E => (self.store.e(), def[0]),
                    Case::Zero => {
                        proof { two.store.still(one.store, v0); }
                        (self.store.bit(false, v0), def[1])
                    }
                    Case::One => {
                        proof { two.store.still(one.store, v0); }
                        (self.store.bit(true, v0), def[2])
                    }
                };
                let ghost three = *self;
                proof { three.store.still(two.store, v1); }
                let l = self.store.call(f, arg, v1);
                proof {
                    let fs = first.known@.functions;
                    two.store.grew_twice(one.store, first.store);
                    three.store.grew_twice(two.store, first.store);
                    self.store.grew_twice(three.store, first.store);
                    self.memo.still(first.store, self.store, fs);
                    self.grew_ok(first);
                    assert(first.store.has(def[0]) && first.store.has(def[1]) && first.store.has(def[2]));
                    self.store.still(first.store, body);
                    let d = fs[f as int];
                    assert(rules::valid_definition(d, f as nat));
                    unfolding::body_is_good(self.store.at(body), f as nat, !(case is E), fs.len());
                    reveal_with_fuel(rules::valid_term, 4);
                }
                Ok((l, body))
            }
            Eqn::Thm(n) => {
                if (n as usize) < self.theorems.len() {
                    proof { assert(self.theorem_ok(n as int)); }
                    if let Some(sides) = self.theorems[n as usize] {
                        return Ok(sides);
                    }
                }
                Err(error("no such theorem"))
            }
        }
    }

    fn fact(&mut self, fact: &Fact) -> (r: Result<(Id, Id)>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).grew(*old(self)),
            r matches Ok(sides) ==> says(final(self).known@, proof::fact(*fact)) is Some
                && states(final(self).store, final(self).defs@.len(), sides,
                    says(final(self).known@, proof::fact(*fact)).unwrap()),
    {
        match fact {
            Fact::Eqn(eqn) => self.equation(*eqn),
            Fact::Term(t) => {
                let t = self.term(t)?;
                Ok((t, t))
            }
        }
    }

    fn rewrite(&mut self, fact: &Fact, path: &Vec<Step>, how: Option<Eqn>) -> (r: Result<(Id, Id)>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).known == old(self).known,
            final(self).defs == old(self).defs,
            r matches Ok((l, r)) ==> {
                let eqn = rules::Equation { l: final(self).store.at(l), r: final(self).store.at(r) };
                &&& states(final(self).store, final(self).defs@.len(), (l, r), eqn)
                &&& rules::allowed(old(self).known@, language::Command::Rewrite(
                    proof::fact(*fact), proof::path(path@), proof::how(how),
                ), rules::adding(old(self).known@, eqn))
            },
    {
        let ghost first = *self;
        let (l, r) = self.fact(fact)?;
        if path.len() == 0 {
            return Err(error("rewrite: a path starts with A or B"));
        }
        let left = match path[0] {
            Step::A => true,
            Step::B => false,
            Step::S => return Err(error("rewrite: a path starts with A or B")),
        };
        let side = if left { l } else { r };
        let ghost middle = *self;
        let rest = path.as_slice().split_at(1).1;
        let ghost steps = proof::path(rest@);
        proof { assert(steps =~= proof::path(path@).drop_first()); }
        let (part, context) = match self.store.focus(side, rest) {
            Some(found) => found,
            None => return Err(error("rewrite: the path doesn't exist")),
        };
        proof { soundness::part_valid(self.store.at(side), steps, self.defs@.len()); }
        let ghost (whole, old_part) = (self.store.at(side), self.store.at(part));
        let new = match how {
            None => normalize(&mut self.store, &self.defs, &mut self.memo, part, None).unwrap(),
            Some(eqn) => {
                let (p, q) = self.equation(eqn)?;
                proof { self.store.still(middle.store, part); }
                let (to, s) = match self.store.pattern_match(p, part) {
                    Some(s) => (q, s),
                    None => match self.store.pattern_match(q, part) {
                        Some(s) => (p, s),
                        None => return Err(error("rewrite: neither side of the equation matches")),
                    },
                };
                let ghost there = *self;
                let new = self.store.subst(to, &s);
                proof {
                    self.store.grew_twice(there.store, middle.store);
                    self.memo.still(there.store, self.store, self.known@.functions);
                }
                new
            }
        };
        let ghost there = *self;
        proof {
            self.grew_ok(middle);
            context.still(middle.store, self.store);
        }
        let changed = context.fill(&mut self.store, new);
        proof {
            self.memo.still(there.store, self.store, self.known@.functions);
            self.grew_ok(there);
            self.store.grew_twice(there.store, middle.store);
            self.store.still(middle.store, l);
            self.store.still(middle.store, r);
            let t = self.store.at(changed);
            assert(t == rules::replace(whole, steps, there.store.at(new)));
            assert(rules::rewritten(first.known@, whole, steps, proof::how(how), t));
            soundness::rewritten_good(first.known@, whole, steps, proof::how(how), t);
        }
        Ok(if left { (changed, r) } else { (l, changed) })
    }

    fn induct(&mut self, f: u32, p: &Term, t: &Term, facts: &[Fact; 3]) -> (r: Result<(Id, Id)>)
        requires old(self).ok(),
        ensures
            final(self).ok(), final(self).known == old(self).known,
            final(self).defs == old(self).defs,
            r matches Ok((l, r)) ==> {
                let eqn = rules::Equation { l: final(self).store.at(l), r: final(self).store.at(r) };
                &&& states(final(self).store, final(self).defs@.len(), (l, r), eqn)
                &&& rules::allowed(old(self).known@, language::Command::Induct(
                    f, proof::term(*p), proof::term(*t),
                    proof::fact(facts[0]), proof::fact(facts[1]), proof::fact(facts[2]),
                ), rules::adding(old(self).known@, eqn))
            },
    {
        let ghost first = *self;
        if f as usize >= self.defs.len() {
            return Err(error("induct: undefined function"));
        }
        let def = self.defs[f as usize];
        proof { self.store.grew_nothing(); }
        let p = self.term(p)?;
        let ghost one = *self;
        let t = self.term(t)?;
        proof {
            self.store.still(one.store, p);
            self.grew_twice(one, first);
            self.def_is(first, f, def);
        }
        let ghost two = *self;
        let p_is_v1 = if let crate::store::Node::Var(1) = self.store.node(p) { true } else { false };
        if !p_is_v1 {
            // At a step, v0 names the suffix. A fixed parameter must have
            // the same value there as in the conclusion on the whole word.
            if !self.store.passes(p, Check::NoV0) {
                return Err(error("induct: the parameter may not contain v0"));
            }
            let check = Check::PassesV1(f);
            if !self.store.passes(def[1], check) || !self.store.passes(def[2], check) {
                return Err(error("induct: with P other than v1, recursive calls must pass v1 unchanged"));
            }
        }
        self.case(f, p, t, None, def[0], &facts[0])?;
        let ghost three = *self;
        proof { self.grew_twice(two, first); self.kept(two, p, t); self.def_is(first, f, def); }
        self.case(f, p, t, Some(false), def[1], &facts[1])?;
        proof { self.grew_twice(three, first); self.kept(three, p, t); self.def_is(first, f, def); }
        let ghost four = *self;
        self.case(f, p, t, Some(true), def[2], &facts[2])?;
        proof { self.grew_twice(four, first); self.kept(four, p, t); }
        let ghost five = *self;
        let v0 = self.store.var(0);
        proof { self.store.still(five.store, p); self.store.still(five.store, t); }
        let ghost six = *self;
        let l = self.store.call(f, v0, p);
        proof {
            self.store.grew_twice(six.store, five.store);
            self.store.still(six.store, t);
            self.memo.still(five.store, self.store, self.known@.functions);
            self.grew_ok(five);
            reveal_with_fuel(rules::valid_term, 2);
        }
        Ok((l, t))
    }

    proof fn kept(self, before: Checker, p: Id, t: Id)
        requires self.grew(before), before.store.has(p), before.store.has(t),
        ensures
            self.store.has(p), self.store.has(t),
            self.store.at(p) == before.store.at(p), self.store.at(t) == before.store.at(t),
    {
        self.store.still(before.store, p);
        self.store.still(before.store, t);
    }

    /// A function's bodies are what is known.
    proof fn def_is(self, before: Checker, f: u32, def: Def)
        requires before.ok(), self.ok(), self.grew(before), f < self.defs@.len(), def == self.defs@[f as int],
        ensures ({
            let d = self.known@.functions[f as int];
            &&& self.store.has(def[0]) && self.store.has(def[1]) && self.store.has(def[2])
            &&& self.store.at(def[0]) == d.base && self.store.at(def[1]) == d.step0
            &&& self.store.at(def[2]) == d.step1
            &&& rules::valid_body(d.base, f as nat, true)
            &&& rules::valid_body(d.step0, f as nat, true)
            &&& rules::valid_body(d.step1, f as nat, true)
        }),
    {
        let d = self.known@.functions[f as int];
        assert(rules::valid_definition(d, f as nat));
        unfolding::base_as_step(d.base, f as nat);
        assert(self.store.has(self.defs@[f as int][0]));
    }

    /// Checks one case of an induction: that a fact states what it has to, where v0
    /// is e, or starts with a bit.
    fn case(&mut self, f: u32, p: Id, t: Id, bit: Option<bool>, body: Id, fact: &Fact) -> (r: Result<()>)
        requires
            old(self).ok(), old(self).store.has(p), old(self).store.has(t), old(self).store.has(body),
            rules::valid_body(old(self).store.at(body), f as nat, true),
        ensures
            final(self).ok(), final(self).grew(*old(self)),
            r is Ok ==> says(old(self).known@, proof::fact(*fact)) == Some(rules::inductive_case(
                f, old(self).store.at(p), old(self).store.at(t),
                match bit {
                    None => language::Term::E,
                    Some(b) => language::Term::Bit(b, Box::new(language::Term::Var(0))),
                },
                old(self).store.at(body),
            )),
    {
        let ghost first = *self;
        proof { self.store.grew_nothing(); }
        let shape = match bit {
            None => self.store.e(),
            Some(b) => {
                let v0 = self.store.var(0);
                let ghost one = *self;
                let shape = self.store.bit(b, v0);
                proof { self.store.grew_twice(one.store, first.store); }
                shape
            }
        };
        let ghost two = *self;
        proof {
            self.store.still(first.store, p);
            self.store.still(first.store, t);
            self.store.still(first.store, body);
        }
        let s = Subst::one(0, shape);
        let l = self.store.subst(t, &s);
        let ghost three = *self;
        proof {
            self.store.still(two.store, p);
            self.store.still(two.store, t);
            self.store.still(two.store, body);
        }
        let r = self.store.hypothesis(f, p, t, body);
        proof {
            self.store.still(three.store, l);
            self.store.grew_twice(three.store, two.store);
            self.store.grew_twice(two.store, first.store);
            self.memo.still(first.store, self.store, self.known@.functions);
            self.grew_ok(first);
        }
        let ghost four = *self;
        let found = self.fact(fact);
        proof { self.grew_twice(four, first); }
        let (x, y) = found?;
        proof {
            self.store.still(four.store, l);
            self.store.still(four.store, r);
        }
        if x.same(&l) && y.same(&r) {
            Ok(())
        } else {
            Err(error("induct: a case doesn't state what the recursion requires"))
        }
    }

    fn qed(&mut self, eqn: Eqn, lhs: &Term, rhs: &Term) -> (r: Result<()>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            r is Ok ==> rules::allowed(old(self).state(), language::Command::Qed(
                proof::eqn(eqn), proof::term(*lhs), proof::term(*rhs),
            ), final(self).state()),
    {
        let l = self.term(lhs)?;
        let ghost one = *self;
        let r = self.term(rhs)?;
        let ghost two = *self;
        proof { self.store.still(one.store, l); }
        let (x, y) = self.equation(eqn)?;
        proof {
            self.store.still(two.store, l);
            self.store.still(two.store, r);
        }
        if x.same(&l) && y.same(&r) {
            Ok(())
        } else {
            Err(error("qed: the fact states something else"))
        }
    }
}

/// Theorems to forget, each with the command after which none cites it, in order
/// of those. Forgetting one can only make a later command fail.
#[verifier::external_body]
fn no_longer_cited(commands: &Vec<Command>) -> Vec<(usize, u32)> {
    crate::last_cited(commands)
}

#[verifier::external_body]
fn at_command(i: usize, why: String) -> String {
    format!("command {i}: {why}")
}

/// Checks a program given as its commands. If this accepts it, it follows the
/// rules, and so every equation that it states is true.
pub fn check_commands(commands: Vec<Command>) -> (r: Result<()>)
    ensures r is Ok ==> {
        let program = proof::program(commands@);
        follows_rules(program) && all_true(program)
            && soundness::valid_functions(language::functions_of(program))
    },
{
    let done = no_longer_cited(&commands);
    let ghost (all, program) = (commands@, proof::program(commands@));
    let count = commands.len();
    // From the last to the first, so that each can be dropped once it's checked.
    let mut todo = reversed(commands);
    let mut checker = Checker::new();
    let ghost start = checker.state();
    let (mut i, mut forgotten) = (0, 0);
    proof { assert(program.take(0) =~= seq![]); }
    while i < count
        invariant
            i <= count, count == all.len(), checker.ok(), program == proof::program(all),
            todo@.len() == count - i,
            forall|k: int| 0 <= k < todo@.len() ==> #[trigger] todo@[k] == all[count - 1 - k],
            start == (State { functions: seq![], theorems: seq![] }),
            rules::runs(start, program.take(i as int), checker.state()),
        decreases count - i,
    {
        let ghost (before, was) = (checker.state(), todo@);
        let command = todo.pop().unwrap();
        proof { assert(was[count - 1 - i] == all[i as int]); }
        match checker.run(&command) {
            Ok(()) => {}
            Err(why) => return Err(at_command(i, why)),
        }
        proof {
            runs_further(start, program.take(i as int), before, program[i as int], checker.state());
            assert(program.take(i as int).push(program[i as int]) =~= program.take(i + 1));
        }
        while forgotten < done.len() && done[forgotten].0 <= i
            invariant
                checker.ok(), rules::runs(start, program.take(i + 1), checker.state()),
            decreases done@.len() - forgotten,
        {
            checker.forget(done[forgotten].1);
            forgotten += 1;
        }
        i += 1;
    }
    proof {
        assert(program.take(i as int) =~= program);
        assert(rules::accepted(program, checker.state()));
        soundness::all_is_true(program, checker.state());
        checker.has_valid_functions();
    }
    Ok(())
}

fn reversed(commands: Vec<Command>) -> (r: Vec<Command>)
    ensures
        r@.len() == commands@.len(),
        forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] == commands@[commands@.len() - 1 - k],
{
    let ghost all = commands@;
    let mut left = commands;
    let mut r: Vec<Command> = Vec::with_capacity(left.len());
    while left.len() > 0
        invariant
            left@.len() + r@.len() == all.len(), left@ == all.take(left@.len() as int),
            forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] == all[all.len() - 1 - k],
        decreases left.len(),
    {
        let ghost was = left@;
        let command = left.pop().unwrap();
        r.push(command);
        proof { assert(left@ =~= all.take(left@.len() as int)); }
    }
    r
}

/// Whether the rules allow every command of a program.
pub open spec fn follows_rules(program: language::Program) -> bool {
    exists|end: State| #[trigger] rules::accepted(program, end)
}

pub proof fn runs_further(
    s: State, program: language::Program, t: State, command: language::Command, u: State,
)
    requires rules::runs(s, program, t), rules::allowed(t, command, u),
    ensures rules::runs(s, program.push(command), u),
    decreases program.len(),
{
    let more = program.push(command);
    if program.len() == 0 {
        assert(more.drop_first() =~= seq![]);
        assert(rules::runs(u, more.drop_first(), u));
        assert(rules::allowed(s, more[0], u));
    } else {
        let next = choose|next: State| #[trigger] rules::allowed(s, program[0], next)
            && rules::runs(next, program.drop_first(), t);
        runs_further(next, program.drop_first(), t, command, u);
        assert(more.drop_first() =~= program.drop_first().push(command));
        assert(rules::allowed(s, more[0], next));
    }
}

/// Checks a program given as a bitstring.
pub fn check_bits(bits: &[bool]) -> (r: Result<()>)
    ensures r is Ok ==> exists|program: language::Program|
        #[trigger] language::encode(program) == bits@ && follows_rules(program) && all_true(program),
{
    let commands = decode(bits)?;
    check_commands(commands)
}

/// Checks a program stored in bytes: its bits, least significant first within
/// each byte, then a `1`, then zeros to the byte boundary.
///
/// If this accepts them, they hold the encoding of a program, only one by
/// `unambiguous`, and every equation that it states is true.
pub fn check_bytes(bytes: &[u8]) -> (r: Result<()>)
    ensures r is Ok ==> exists|program: language::Program| {
        &&& language::holds(bytes@, #[trigger] language::encode(program))
        // There is no other that it could be.
        &&& forall|other: language::Program|
            language::holds(bytes@, #[trigger] language::encode(other)) ==> other == program
        &&& follows_rules(program) && all_true(program)
    },
{
    let bits = unpad(bytes)?;
    check_bits(&bits)?;
    proof {
        let program = choose|program: language::Program|
            #[trigger] language::encode(program) == bits@ && follows_rules(program) && all_true(program);
        assert forall|other: language::Program|
            language::holds(bytes@, #[trigger] language::encode(other)) implies other == program by {
            crate::unambiguous::holds_one_program(bytes@, program, other);
        }
    }
    Ok(())
}

} // verus!

impl Default for Checker {
    fn default() -> Checker {
        Checker::new()
    }
}

impl Checker {
    /// What a fact states, if it exists: its left and right sides.
    ///
    /// This is for looking at proofs. The checker itself never needs it, and
    /// a term that shares subterms can be far larger written out like this.
    pub fn statement(&mut self, eqn: Eqn) -> Option<(Term, Term)> {
        let (lhs, rhs) = self.equation(eqn).ok()?;
        Some((self.store.term(lhs), self.store.term(rhs)))
    }
}
