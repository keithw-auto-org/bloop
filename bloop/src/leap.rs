//! Leaps: what a call does with the next few bits of its first argument,
//! whatever comes after them.
//!
//! `fN 01100101.v0 B` can often be unfolded eight times without knowing v0.
//! What it becomes then is true of any v0, so it can be remembered, and used
//! whenever those bits come up again. That is all a leap is: the normal form
//! of a call that has variables for the parts it didn't need.

use crate::hash::Counts;
use std::cell::RefCell;
use crate::store::{Call, Id, Moved, Node, Store};
use crate::table::Table;
#[cfg(verus_only)]
use crate::{language::*, proof::with_bits, rules::*, store::no_variables, unfolding::*};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// The lengths of leaps, in bits. A long one is made from short ones.
pub const LENGTHS: [u32; 2] = [1, 8];

/// How much a leap takes of the call's second argument.
#[derive(Clone, Copy, PartialEq, Eq)]
#[verifier::external_derive]
pub enum Part {
    Nothing,
    /// Its first 8 bits.
    Front,
    /// Its first 16 bits. A function that goes over text by characters needs that: first it has
    /// how much was read of one, and then what it's doing. What comes after that can be long,
    /// and be something else each time.
    Wide,
    /// Everything, which has to be without variables.
    Whole,
}

impl Part {
    /// The one that takes more than this, if there is one.
    pub fn more(self) -> Option<Part> {
        match self {
            Part::Nothing => Some(Part::Front),
            Part::Front => Some(Part::Wide),
            Part::Wide => Some(Part::Whole),
            Part::Whole => None,
        }
    }

    /// How often a leap has to be wanted before it's made. One that takes
    /// everything is less likely to be of use again: to print a number for
    /// the second time, say.
    pub fn enough(self) -> u32 {
        match self {
            Part::Whole => 5,
            _ => 2,
        }
    }
}

#[derive(Clone, Copy)]
#[verifier::external_derive]
pub enum Leap {
    /// It was wanted this many times. After enough, it is worth making.
    Wanted(u32),
    /// Its normal form.
    To(Id),
    /// Its normal form is the leading bits of the first term, and then the
    /// same function of v0 and the second term, which is v1 with some bits in
    /// front, or has no variables. So another leap can follow at once.
    Again(Id, Id),
    /// It takes more of the second argument.
    More,
}

pub open spec fn call_term(store: Store, call: Call) -> Term {
    Term::Call(call.f, Box::new(store.at(call.a)), Box::new(store.at(call.b)))
}

/// Whether a term can be evaluated with values for v0 and v1.
pub open spec fn code_good(store: Store, fs: Functions, t: Id) -> bool {
    store.has(t) && valid_term(store.at(t), fs.len()) && only_v0_v1(store.at(t))
}

/// Whether a leap is right: the call reaches what it says, whatever v0 and v1
/// are.
pub open spec fn leap_ok(store: Store, fs: Functions, call: Call, leap: Leap) -> bool {
    match leap {
        Leap::Wanted(_) | Leap::More => true,
        Leap::To(to) => store.has(call.a) && store.has(call.b) && code_good(store, fs, to)
            && reaches(fs, call_term(store, call), store.at(to)),
        Leap::Again(out, next) => store.has(call.a) && store.has(call.b)
            && code_good(store, fs, out) && code_good(store, fs, next)
            && reaches(fs, call_term(store, call), store.at(out))
            && settled(fs, store.at(next))
            && goes_again(call.f, store.at(out), store.at(next)),
    }
}

/// Whether t is some bits, and then fN of v0 and `next`, which is v1 with some
/// bits in front or has no variables.
pub open spec fn goes_again(f: u32, t: Term, next: Term) -> bool {
    let rest = Term::Call(f, Box::new(Term::Var(0)), Box::new(next));
    &&& t == with_bits(leading_bits(t), rest)
    &&& no_variables(next) || next == with_bits(leading_bits(next), Term::Var(1))
}

/// A leap is still right in a store where its terms mean the same.
pub proof fn still_leap(before: Store, now: Store, fs: Functions, call: Call, leap: Leap)
    requires leap_ok(before, fs, call, leap), now.grew(before),
    ensures leap_ok(now, fs, call, leap),
{
    match leap {
        Leap::To(to) => {
            now.still(before, call.a);
            now.still(before, call.b);
            now.still(before, to);
        }
        Leap::Again(out, next) => {
            now.still(before, call.a);
            now.still(before, call.b);
            now.still(before, out);
            now.still(before, next);
        }
        _ => {}
    }
}

/// What to do for each function.
#[derive(Clone, Copy)]
#[verifier::external_derive]
pub struct Plan {
    /// The first of `LENGTHS` to use, or none if this is their number.
    pub shortest: usize,
    /// How many leaps were made, and how many turned out to be too much work.
    pub made: u32,
    pub failed: u32,
    /// The least that leaps of each length take of the second argument.
    pub part: [Part; 2],
    /// How many short leaps were made, and how much work they save together.
    pub short: (u32, u32),
    /// Each bit of its first argument is in front of its value: `append` is
    /// like this. So all leading bits can be copied at once.
    pub copies: bool,
    /// Whether the steps for 0 and 1 are certain to need the second argument.
    /// Only then may it be evaluated early, but that isn't about being right.
    pub strict: [bool; 2],
    /// Whether its bodies have no calls. Then it's done in one step, which isn't worth
    /// remembering.
    pub is_simple: bool,
    /// Whether a step calls the function itself more than once. That relies on calls being
    /// remembered, which they aren't inside of a leap.
    pub calls_twice: bool,
}

/// Whether a step is `B.fN v0 v1`, for the bit B that it is for.
pub open spec fn copies_bit(n: u32, step: Term, bit: bool) -> bool {
    step == Term::Bit(bit, Box::new(
        Term::Call(n, Box::new(Term::Var(0)), Box::new(Term::Var(1))),
    ))
}

fn copies(store: &Store, n: u32, step: Id, bit: bool) -> (r: bool)
    requires store.ok(), store.has(step),
    ensures r ==> copies_bit(n, store.at(step), bit),
{
    if let Node::Bit(b, rest) = store.node(step) {
        if let Node::Call(f, x, y) = store.node(rest) {
            if let (Node::Var(0), Node::Var(1)) = (store.node(x), store.node(y)) {
                return b == bit && f == n;
            }
        }
    }
    false
}

/// Whether leaps may help. How often does each step call its own function?
/// Twice could be the same call twice, and a leap would double that for every
/// bit.
#[verifier::external_body]
fn calls_itself_once(store: &Store, n: u32, steps: [Id; 2]) -> bool {
    let own = steps.map(|body| store.count_calls(body, n));
    own.iter().all(|&n| n <= 1) && own.contains(&1)
}

/// `Plan::calls_twice` for `fN`.
#[verifier::external_body]
fn calls_itself_twice(store: &Store, n: u32, steps: [Id; 2]) -> bool {
    steps.iter().any(|&body| store.count_calls(body, n) > 1)
}

/// `Plan::strict` for `fN`. This may miss some steps, but is right about others.
#[verifier::external_body]
fn strict(store: &Store, n: u32, bodies: [Id; 3]) -> [bool; 2] {
    let [base, step0, step1] = bodies;
    // The first thing that a term evaluates is what its bits and then its
    // calls' first arguments lead to. A recursive call may be supposed to need
    // its second argument, by induction, if that makes every body need it.
    let leads_to_v1 = |mut t: Id, suppose: bool| loop {
        match store.node(store.skip_bits(t)) {
            Node::Call(f, a, b) => t = if suppose && f == n { b } else { a },
            node => return node == Node::Var(1),
        }
    };
    let all = [base, step0, step1].into_iter().all(|body| leads_to_v1(body, true));
    [step0, step1].map(|step| leads_to_v1(step, all))
}

/// The least work that a leap should save, counting each step of the evaluator.
const WORTHWHILE: u32 = 32;

/// How often each function was unfolded, or leaped with. This is only for people.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
struct Steps(RefCell<Vec<u64>>);

impl Steps {
    #[verifier::external_body]
    fn new() -> Steps {
        Steps::default()
    }

    #[verifier::external_body]
    fn count(&self, f: u32) {
        let mut steps = self.0.borrow_mut();
        if steps.len() <= f as usize {
            steps.resize(f as usize + 1, 0);
        }
        steps[f as usize] += 1;
    }
}

/// How often calls were wanted as leaps. This only decides which ones to make.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
struct Wanted(Counts);

impl Wanted {
    #[verifier::external_body]
    fn new() -> Wanted {
        Wanted(Counts::new())
    }

    /// How often this was wanted, with this time.
    #[verifier::external_body]
    fn see(&mut self, call: &Call) -> u32 {
        self.0.see(call).into()
    }
}

#[derive(Clone, Default)]
#[verifier::external_derive]
pub struct Leaps {
    /// For calls whose first argument is some bits and then v0. The second one is
    /// v1, or bits and then v1, or a term without variables.
    known: Table<Call, Leap>,
    /// How often others were wanted.
    wanted: Wanted,
    by_function: Steps,
    plans: Vec<Plan>,
    /// For tests: never leap, and count the leaps that are used.
    #[cfg(test)]
    pub off: bool,
    #[cfg(test)]
    pub used: usize,
    /// For tests: count the evaluator's steps, including those to make leaps.
    #[cfg(test)]
    pub steps: usize,
}

impl Leaps {
    pub fn new() -> (leaps: Leaps)
        ensures forall|store: Store, fs: Functions| #[trigger] leaps.ok(store, fs),
    {
        Leaps {
            known: Table::new(),
            wanted: Wanted::new(),
            by_function: Steps::new(),
            plans: Vec::new(),
            #[cfg(test)]
            off: false,
            #[cfg(test)]
            used: 0,
            #[cfg(test)]
            steps: 0,
        }
    }

    /// Whether all leaps are right, and what the plans say about copying.
    pub closed spec fn ok(self, store: Store, fs: Functions) -> bool {
        &&& self.known_ok(store, fs)
        &&& self.plans_ok(fs)
    }

    pub closed spec fn tables_ok(self) -> bool {
        self.known.ok()
    }

    pub proof fn ok_tables(self, store: Store, fs: Functions)
        requires self.ok(store, fs),
        ensures self.tables_ok(),
    {
    }

    spec fn known_ok(self, store: Store, fs: Functions) -> bool {
        self.known.ok() && forall|call: Call, leap: Leap| #[trigger] self.known.has(call, leap)
            ==> leap_ok(store, fs, call, leap)
    }

    spec fn plans_ok(self, fs: Functions) -> bool {
        forall|n: int| 0 <= n < self.plans@.len() && (#[trigger] self.plans@[n]).copies ==> {
            &&& n < fs.len()
            &&& copies_bit(n as u32, fs[n].step0, false)
            &&& copies_bit(n as u32, fs[n].step1, true)
        }
    }

    pub proof fn still(self, before: Store, now: Store, fs: Functions)
        requires self.ok(before, fs), now.grew(before),
        ensures self.ok(now, fs),
    {
        assert forall|call: Call, leap: Leap| #[trigger] self.known.has(call, leap)
            implies leap_ok(now, fs, call, leap) by {
            still_leap(before, now, fs, call, leap);
        }
    }

    /// It's still right when there are more functions after the same ones.
    pub proof fn more_functions_ok(self, store: Store, fs: Functions, more: Functions)
        requires self.ok(store, fs), has_more(more, fs),
        ensures self.ok(store, more),
    {
        assert forall|call: Call, leap: Leap| #[trigger] self.known.has(call, leap)
            implies leap_ok(store, more, call, leap) by {
            assert(leap_ok(store, fs, call, leap));
            match leap {
                Leap::To(to) => {
                    reaches_with_more(fs, more, call_term(store, call), store.at(to));
                    crate::soundness::more_functions(store.at(to), fs.len(), more.len());
                }
                Leap::Again(out, next) => {
                    reaches_with_more(fs, more, call_term(store, call), store.at(out));
                    settled_with_more(fs, more, store.at(next));
                    crate::soundness::more_functions(store.at(out), fs.len(), more.len());
                    crate::soundness::more_functions(store.at(next), fs.len(), more.len());
                }
                _ => {}
            }
        }
        assert forall|n: int| 0 <= n < self.plans@.len() && (#[trigger] self.plans@[n]).copies implies {
            &&& n < more.len()
            &&& copies_bit(n as u32, more[n].step0, false)
            &&& copies_bit(n as u32, more[n].step1, true)
        } by {
            assert(more.take(fs.len() as int)[n] == more[n]);
        }
    }

    /// Plans for the functions defined since the last time.
    pub fn plan(&mut self, store: &Store, defs: &[[Id; 3]])
        requires
            old(self).ok(*store, crate::eval::functions(*store, defs@)),
            store.ok(), crate::eval::defs_ok(*store, defs@), defs@.len() < u32::MAX,
        ensures final(self).ok(*store, crate::eval::functions(*store, defs@)),
    {
        let ghost fs = crate::eval::functions(*store, defs@);
        let mut n = self.plans.len();
        let count = defs.len();
        while n < count
            invariant
                self.ok(*store, fs), n == self.plans@.len(), count == defs@.len(), count < u32::MAX,
                store.ok(), crate::eval::defs_ok(*store, defs@),
                fs == crate::eval::functions(*store, defs@),
            decreases count - n,
        {
            let bodies = defs[n];
            let (step0, step1) = (bodies[1], bodies[2]);
            // Whether it copies each bit, and does nothing else.
            let copies = copies(store, n as u32, step0, false) && copies(store, n as u32, step1, true);
            let once = calls_itself_once(store, n as u32, [step0, step1]);
            let shortest = if once && !copies { 0 } else { 2 };
            #[cfg(test)]
            let (shortest, copies) = if self.off { (2, false) } else { (shortest, copies) };
            let ghost before = self.plans@;
            self.plans.push(Plan {
                shortest,
                made: 0,
                failed: 0,
                part: [Part::Nothing, Part::Nothing],
                short: (0, 0),
                copies,
                strict: strict(store, n as u32, bodies),
                is_simple: store.fns(bodies[0]) == 0 && store.fns(bodies[1]) == 0
                    && store.fns(bodies[2]) == 0,
                calls_twice: calls_itself_twice(store, n as u32, [step0, step1]),
            });
            proof {
                assert forall|k: int| 0 <= k < self.plans@.len() && (#[trigger] self.plans@[k]).copies
                    implies {
                        &&& k < fs.len()
                        &&& copies_bit(k as u32, fs[k].step0, false)
                        &&& copies_bit(k as u32, fs[k].step1, true)
                    } by {
                    if k < before.len() { assert(self.plans@[k] == before[k]); }
                }
            }
            n += 1;
        }
    }

    /// The plan for `fN`.
    pub fn plan_of(&self, f: u32) -> (plan: Plan)
        ensures forall|store: Store, fs: Functions| #[trigger] self.ok(store, fs) && plan.copies ==> {
            &&& f < fs.len()
            &&& copies_bit(f, fs[f as int].step0, false)
            &&& copies_bit(f, fs[f as int].step1, true)
        },
    {
        if (f as usize) < self.plans.len() {
            self.plans[f as usize]
        } else {
            let part = [Part::Nothing, Part::Nothing];
            Plan { shortest: 2, made: 0, failed: 0, part, short: (0, 0), copies: false, strict: [false, false], is_simple: false, calls_twice: false }
        }
    }

    /// Changes when `fN` leaps, but not whether it copies.
    fn change_plan(&mut self, f: u32, plan: Plan)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        if (f as usize) < self.plans.len() && (!plan.copies || self.plans[f as usize].copies) {
            let ghost before = self.plans@;
            self.plans[f as usize] = plan;
            proof {
                assert forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
                    implies self.ok(store, fs) by {
                    assert forall|n: int| 0 <= n < self.plans@.len() && (#[trigger] self.plans@[n]).copies
                        implies {
                            &&& n < fs.len()
                            &&& copies_bit(n as u32, fs[n].step0, false)
                            &&& copies_bit(n as u32, fs[n].step1, true)
                        } by { assert(before[n].copies); }
                }
            }
        }
    }

    /// Counts a step of `fN`, for people.
    pub fn count(&self, f: u32) {
        self.by_function.count(f);
    }

    /// Counts a leap that was made, and the work it saves each time it's used.
    pub fn made(&mut self, f: u32, length: usize, work: u32)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        let mut plan = self.plan_of(f);
        plan.made = plan.made.saturating_add(1);
        if length == 0 {
            let (count, saved) = plan.short;
            let count = if count < u32::MAX { count + 1 } else { count };
            let saved = if saved < u32::MAX - work { saved + work } else { u32::MAX };
            plan.short = (count, saved);
            // To find a leap takes about as long as this much work. After a
            // few, stop using short ones if they aren't worth it.
            if count == 4 && saved < 4 * WORTHWHILE && plan.shortest == 0 {
                plan.shortest = 1;
            }
        }
        self.change_plan(f, plan);
    }

    /// Counts a leap that was too much work to make. One may be so just because of what comes
    /// up at one place. But if there are many of them, `fN` doesn't leap from now on.
    pub fn failed(&mut self, f: u32)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        let mut plan = self.plan_of(f);
        plan.failed = plan.failed.saturating_add(1);
        if plan.failed > 3 && plan.failed > plan.made / 8 {
            plan.shortest = 2;
        }
        self.change_plan(f, plan);
    }

    /// From now on, leaps of this length for `fN` take the front of its second
    /// argument.
    pub fn take_front(&mut self, f: u32, length: usize)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        let mut plan = self.plan_of(f);
        if length < 2 {
            plan.part[length] = Part::Front;
        }
        self.change_plan(f, plan);
    }

    /// The leap for a call, unless this is the first time that it's wanted.
    pub fn get(&mut self, call: Call) -> (r: Option<Leap>)
        requires old(self).tables_ok(),
        ensures
            final(self).tables_ok(),
            forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
                ==> final(self).ok(store, fs)
                    && (r matches Some(leap) ==> leap_ok(store, fs, call, leap)),
    {
        let leap = self.known.get(&call);
        if leap.is_none() {
            // Whether it's worth making only depends on how often it was wanted before.
            let times = self.wanted.see(&call);
            return if times < 2 { None } else { Some(Leap::Wanted(times - 1)) };
        }
        leap
    }

    /// Changes the leap for a call.
    pub fn set(&mut self, call: Call, leap: Leap)
        requires old(self).tables_ok(),
        ensures
            final(self).tables_ok(),
            forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
                && leap_ok(store, fs, call, leap) ==> final(self).ok(store, fs),
    {
        self.known.insert(call, leap);
    }

    /// Forgets all leaps if there are many.
    pub fn limit(&mut self)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        if self.known.len() > 1 << 18 {
            self.known.clear();
        }
    }

    /// Updates the leaps after a collection that `moved` each term. It drops any
    /// whose terms are gone.
    pub fn update(&mut self, moved: &Moved)
        requires old(self).tables_ok(),
        ensures forall|before: Store, now: Store, fs: Functions|
            #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                ==> final(self).ok(now, fs),
    {
        let (calls, leaps) = self.known.take();
        let mut i = 0;
        while i < calls.len()
            invariant
                i <= calls@.len(), calls@.len() == leaps@.len(), self.plans == old(self).plans,
                self.known.ok(),
                forall|k: int| 0 <= k < calls@.len()
                    ==> old(self).known.has(#[trigger] calls@[k], leaps@[k]),
                forall|before: Store, now: Store, fs: Functions|
                    #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                        ==> self.known_ok(now, fs),
            decreases calls@.len() - i,
        {
            let (call, leap) = (calls[i], leaps[i]);
            proof { assert(old(self).known.has(calls@[i as int], leaps@[i as int])); }
            if let (Some(a), Some(b)) = (moved.get(call.a), moved.get(call.b)) {
                let leap = match leap {
                    Leap::To(to) => match moved.get(to) {
                        Some(to) => Some(Leap::To(to)),
                        None => None,
                    },
                    Leap::Again(out, next) => match (moved.get(out), moved.get(next)) {
                        (Some(out), Some(next)) => Some(Leap::Again(out, next)),
                        _ => None,
                    },
                    leap => Some(leap),
                };
                if let Some(leap) = leap {
                    let call = Call { f: call.f, a, b };
                    self.known.insert(call, leap);
                }
            }
            i += 1;
        }
    }
}

} // verus!

impl Leaps {
    /// The terms that a collection has to keep: those of leaps that were made.
    pub fn roots(&self) -> impl Iterator<Item = Id> {
        self.known.iter().flat_map(|(call, leap)| {
            let to = match leap {
                Leap::Wanted(_) => return [None; 4],
                Leap::To(to) => [Some(to), None],
                Leap::Again(out, next) => [Some(out), Some(next)],
                Leap::More => [None; 2],
            };
            [Some(call.a), Some(call.b), to[0], to[1]]
        }).flatten()
    }
}

impl Leaps {
    /// How often each function was unfolded, or leaped with.
    pub fn by_function(&self) -> Vec<u64> {
        self.by_function.0.borrow().clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Term;

    #[test]
    fn a_function_is_only_given_up_if_it_fails_often() {
        // It copies all but the first bits of a string, so it can leap.
        let mut store = Store::new();
        let rest = || Term::call(0, Term::var(0), Term::e());
        let bodies = [Term::e(), rest().after([false]), rest()].map(|t| store.add(&t));
        let mut leaps = Leaps::new();
        leaps.plan(&store, &vec![bodies]);
        let can_leap = |leaps: &Leaps| leaps.plan_of(0).shortest < 2;
        assert!(can_leap(&leaps));
        // One failure was enough once. In a long text, that made everything after it slow.
        (0..100).for_each(|_| leaps.made(0, 1, 100));
        (0..12).for_each(|_| leaps.failed(0));
        assert!(can_leap(&leaps));
        // But this one doesn't work.
        (0..12).for_each(|_| leaps.failed(0));
        assert!(!can_leap(&leaps));
    }
}
