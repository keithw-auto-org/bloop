//! Leaps: what a call does with the next few bits of its first argument,
//! whatever comes after them.
//!
//! `fN 01100101.v0 B` can often be unfolded eight times without knowing v0.
//! What it becomes then is true of any v0, so it can be remembered, and used
//! whenever those bits come up again. That is all a leap is: the normal form
//! of a call that has variables for the parts it didn't need.

use crate::hash::Index;
use crate::store::{Call, Id, Moved, Node, Store};
use crate::table::Key;
#[cfg(verus_only)]
use crate::{language::*, proof::with_bits, rules::*, store::no_variables, unfolding::*};
use std::borrow::Borrow;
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
    /// Its first eight bits.
    Front,
    /// Everything, which has to be without variables.
    Whole,
}

impl Part {
    /// The one that takes more than this, if there is one.
    pub fn more(self) -> Option<Part> {
        match self {
            Part::Nothing => Some(Part::Front),
            Part::Front => Some(Part::Whole),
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

#[derive(Clone, Copy)]
#[verifier::external_derive]
struct Known {
    /// Here a is bits and then v0. And b is v1, or bits and then v1, or a term
    /// without variables.
    call: Call,
    leap: Leap,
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

/// Finds a call's position, or says that it isn't there. Either may be wrong.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
struct CallFinder(Index);

impl CallFinder {
    #[verifier::external_body]
    fn new() -> CallFinder {
        CallFinder::default()
    }

    /// If this is `None`, it expects the call to be added at the end.
    #[verifier::external_body]
    fn find_or_add(&mut self, call: &Call, known: &Vec<Known>) -> Option<u32> {
        self.0.find_or_add(call, known)
    }

    #[verifier::external_body]
    fn clear(&mut self) {
        self.0.clear();
    }
}

#[derive(Clone, Default)]
#[verifier::external_derive]
pub struct Leaps {
    known: Vec<Known>,
    finder: CallFinder,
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
            known: Vec::new(),
            finder: CallFinder::new(),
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

    spec fn known_ok(self, store: Store, fs: Functions) -> bool {
        forall|i: int| 0 <= i < self.known@.len()
            ==> leap_ok(store, fs, (#[trigger] self.known@[i]).call, self.known@[i].leap)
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
        assert forall|i: int| 0 <= i < self.known@.len()
            implies leap_ok(now, fs, (#[trigger] self.known@[i]).call, self.known@[i].leap) by {
            still_leap(before, now, fs, self.known@[i].call, self.known@[i].leap);
        }
    }

    /// It's still right when there are more functions after the same ones.
    pub proof fn more_functions_ok(self, store: Store, fs: Functions, more: Functions)
        requires self.ok(store, fs), has_more(more, fs),
        ensures self.ok(store, more),
    {
        assert forall|i: int| 0 <= i < self.known@.len()
            implies leap_ok(store, more, (#[trigger] self.known@[i]).call, self.known@[i].leap) by {
            let (call, leap) = (self.known@[i].call, self.known@[i].leap);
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
                part: [Part::Nothing, Part::Nothing],
                short: (0, 0),
                copies,
                strict: strict(store, n as u32, bodies),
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
            Plan { shortest: 2, part, short: (0, 0), copies: false, strict: [false, false] }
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

    /// Counts a leap that was made, and the work it saves each time it's used.
    pub fn made(&mut self, f: u32, length: usize, work: u32)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        if length == 0 {
            let mut plan = self.plan_of(f);
            let (count, saved) = plan.short;
            let count = if count < u32::MAX { count + 1 } else { count };
            let saved = if saved < u32::MAX - work { saved + work } else { u32::MAX };
            plan.short = (count, saved);
            // To find a leap takes about as long as this much work. After a
            // few, stop using short ones if they aren't worth it.
            if count == 4 && saved < 4 * WORTHWHILE && plan.shortest == 0 {
                plan.shortest = 1;
            }
            self.change_plan(f, plan);
        }
    }

    /// From now on, `fN` doesn't leap.
    pub fn stop(&mut self, f: u32)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        let mut plan = self.plan_of(f);
        plan.shortest = 2;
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

    /// The position of a call's leap, and the leap, unless this is the first
    /// time that it's wanted.
    pub fn get(&mut self, call: Call) -> (r: Option<(usize, Leap)>)
        ensures
            forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
                ==> final(self).ok(store, fs)
                    && (r matches Some((_, leap)) ==> leap_ok(store, fs, call, leap)),
    {
        if let Some(i) = self.finder.find_or_add(&call, &self.known) {
            let i = i as usize;
            if i < self.known.len() && self.known[i].call.same(&call) {
                proof { assert(self.known@[i as int].call == call); }
                return Some((i, self.known[i].leap));
            }
        }
        let ghost before = self.known@;
        self.known.push(Known { call, leap: Leap::Wanted(1) });
        proof {
            assert forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
                implies self.ok(store, fs) by {
                assert forall|i: int| 0 <= i < self.known@.len() implies
                    leap_ok(store, fs, (#[trigger] self.known@[i]).call, self.known@[i].leap) by {
                    if i < before.len() { assert(self.known@[i] == before[i]); }
                }
            }
        }
        None
    }

    /// Changes the leap for a call, which was at this position.
    pub fn set(&mut self, i: usize, call: Call, leap: Leap)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            && leap_ok(store, fs, call, leap) ==> final(self).ok(store, fs),
    {
        if i < self.known.len() && self.known[i].call.same(&call) {
            let ghost before = self.known@;
            self.known[i] = Known { call, leap };
            proof {
                assert forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
                    && leap_ok(store, fs, call, leap) implies self.ok(store, fs) by {
                    assert forall|k: int| 0 <= k < self.known@.len() implies
                        leap_ok(store, fs, (#[trigger] self.known@[k]).call, self.known@[k].leap) by {
                        if k != i { assert(self.known@[k] == before[k]); }
                    }
                }
            }
        }
    }

    /// Forgets all leaps if there are many.
    pub fn limit(&mut self)
        ensures forall|store: Store, fs: Functions| #[trigger] old(self).ok(store, fs)
            ==> final(self).ok(store, fs),
    {
        if self.known.len() > 1 << 18 {
            self.known.clear();
            self.finder.clear();
        }
    }

    /// Updates the leaps after a collection that `moved` each term. It drops any
    /// whose terms are gone.
    pub fn update(&mut self, moved: &Moved)
        ensures forall|before: Store, now: Store, fs: Functions|
            #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                ==> final(self).ok(now, fs),
    {
        let mut known: Vec<Known> = Vec::new();
        std::mem::swap(&mut known, &mut self.known);
        self.finder.clear();
        let mut i = 0;
        while i < known.len()
            invariant
                known@ == old(self).known@, self.plans == old(self).plans, i <= known@.len(),
                forall|before: Store, now: Store, fs: Functions|
                    #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                        ==> self.known_ok(now, fs),
            decreases known@.len() - i,
        {
            let (call, leap) = (known[i].call, known[i].leap);
            let ghost was = self.known@;
            if let (Some(a), Some(b)) = (moved.get(call.a), moved.get(call.b)) {
                let leap = match leap {
                    Leap::To(to) => match moved.get(to) {
                        Some(to) => Leap::To(to),
                        None => Leap::Wanted(0),
                    },
                    Leap::Again(out, next) => match (moved.get(out), moved.get(next)) {
                        (Some(out), Some(next)) => Leap::Again(out, next),
                        _ => Leap::Wanted(0),
                    },
                    leap => leap,
                };
                let call = Call { f: call.f, a, b };
                if self.finder.find_or_add(&call, &self.known).is_none() {
                    self.known.push(Known { call, leap });
                    proof {
                        assert forall|before: Store, now: Store, fs: Functions|
                            #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                                implies self.known_ok(now, fs) by {
                            assert(leap_ok(before, fs, known@[i as int].call, known@[i as int].leap));
                            assert(leap_ok(now, fs, call, leap));
                            assert forall|k: int| 0 <= k < self.known@.len() implies
                                leap_ok(now, fs, (#[trigger] self.known@[k]).call, self.known@[k].leap) by {
                                if k < was.len() { assert(self.known@[k] == was[k]); }
                            }
                        }
                    }
                }
            }
            i += 1;
        }
    }
}

} // verus!

impl Borrow<Call> for Known {
    fn borrow(&self) -> &Call {
        &self.call
    }
}

impl Leaps {
    /// The terms that a collection has to keep: those of leaps that were made.
    pub fn roots(&self) -> impl Iterator<Item = Id> {
        self.known.iter().flat_map(|known| {
            let to = match known.leap {
                Leap::Wanted(_) => return [None; 4],
                Leap::To(to) => [Some(to), None],
                Leap::Again(out, next) => [Some(out), Some(next)],
                Leap::More => [None; 2],
            };
            [Some(known.call.a), Some(known.call.b), to[0], to[1]]
        }).flatten()
    }
}
