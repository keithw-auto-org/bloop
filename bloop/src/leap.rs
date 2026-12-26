//! Leaps: what a call does with the next few bits of its first argument,
//! whatever comes after them.
//!
//! `fN 01100101.v0 B` can often be unfolded eight times without knowing v0.
//! What it becomes then is true of any v0, so it can be remembered, and used
//! whenever those bits come up again. That is all a leap is: the normal form
//! of a call that has variables for the parts it didn't need.

use crate::hash::Index;
use crate::store::{Id, Moved, Node, Store};
use std::borrow::Borrow;

/// The lengths of leaps, in bits. A long one is made from short ones.
pub const LENGTHS: [u32; 2] = [1, 8];

/// How much a leap takes of the call's second argument.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    Nothing,
    /// Its first eight bits.
    Front,
    /// Everything, which has to be without variables.
    Whole,
}

impl Part {
    /// This and those that take more.
    pub fn or_more(self) -> impl Iterator<Item = Part> {
        [Part::Nothing, Part::Front, Part::Whole].into_iter().filter(move |part| *part >= self)
    }

    /// How often a leap has to be wanted before it's made. One that takes
    /// everything is less likely to be of use again: to print a number for
    /// the second time, say.
    pub fn enough(self) -> u32 {
        if self == Part::Whole { 5 } else { 2 }
    }
}

/// The call `fN a b`, where a is bits and then v0. And b is v1, or bits and
/// then v1, or a term without variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Call {
    pub f: u32,
    pub a: Id,
    pub b: Id,
}

#[derive(Clone, Copy)]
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

#[derive(Clone)]
struct Known {
    call: Call,
    leap: Leap,
}

impl Borrow<Call> for Known {
    fn borrow(&self) -> &Call {
        &self.call
    }
}

/// What to do for each function.
#[derive(Clone, Copy)]
pub struct Plan {
    /// The first of `LENGTHS` to use, or none if this is their number.
    pub shortest: usize,
    /// The least that leaps of each length take of the second argument.
    pub part: [Part; LENGTHS.len()],
    /// How many short leaps were made, and how much work they save together.
    short: (u32, u32),
    /// Each bit of its first argument is in front of its value: `append` is
    /// like this. So all leading bits can be copied at once.
    pub copies: bool,
    /// Whether the base, the step for 0 and the step for 1 are certain to need
    /// the second argument. Only then may it be evaluated early.
    pub strict: [bool; 3],
}

/// Whether a step is `B.fN v0 v1`, for the bit B that it is for.
fn copies(store: &Store, n: u32, step: Id, bit: bool) -> bool {
    let Node::Bit(b, rest) = store.node(step) else { return false };
    let Node::Call(f, x, y) = store.node(rest) else { return false };
    b == bit && f == n && store.node(x) == Node::Var(0) && store.node(y) == Node::Var(1)
}

impl Plan {
    /// Counts a leap that was made, and the work it saves each time it's used.
    pub fn made(&mut self, length: usize, work: u32) {
        if length == 0 {
            self.short.0 += 1;
            self.short.1 = self.short.1.saturating_add(work);
            // To find a leap takes about as long as this much work. After a
            // few, stop using short ones if they aren't worth it.
            if self.short.0 == 4 && self.short.1 < 4 * WORTHWHILE {
                self.shortest = self.shortest.max(1);
            }
        }
    }
}

/// The least work that a leap should save, counting each step of the evaluator.
const WORTHWHILE: u32 = 32;

#[derive(Clone, Default)]
pub struct Leaps {
    known: Vec<Known>,
    index: Index,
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
    /// Plans for the functions defined since the last time.
    pub fn plan(&mut self, store: &Store, defs: &[[Id; 3]]) {
        for (n, [_, step0, step1]) in defs.iter().enumerate().skip(self.plans.len()) {
            // How often each step calls its own function. Twice could be the
            // same call twice, and a leap would double that for every bit.
            let own = [step0, step1].map(|&body| store.count_calls(body, n as u32));
            let once = own.iter().all(|&n| n <= 1) && own.contains(&1);
            // Whether it copies each bit, and does nothing else.
            let copies = copies(store, n as u32, *step0, false)
                && copies(store, n as u32, *step1, true);
            let shortest = if once && !copies { 0 } else { LENGTHS.len() };
            #[cfg(test)]
            let (shortest, copies) =
                if self.off { (LENGTHS.len(), false) } else { (shortest, copies) };
            let part = [Part::Nothing; LENGTHS.len()];
            let strict = self.strict(store, n as u32, &defs[n]);
            self.plans.push(Plan { shortest, part, short: (0, 0), copies, strict });
        }
    }

    /// `Plan::strict` for `fN`, given the plans for the functions before it.
    fn strict(&self, store: &Store, n: u32, bodies: &[Id; 3]) -> [bool; 3] {
        // By induction on the first argument, a recursive call needs its second
        // argument if every body does. So suppose that, and see if it holds.
        let suppose = |own: bool| {
            bodies.map(|body| {
                // Everything in `todo` is certain to be evaluated.
                let mut todo = vec![body];
                while let Some(t) = todo.pop() {
                    match store.node(store.skip_bits(t)) {
                        Node::Var(x) if x == 1 => return true,
                        Node::Call(f, a, b) => {
                            let strict =
                                if f == n { [own; 3] } else { self.plans[f as usize].strict };
                            let needs_b = match store.node(a) {
                                Node::E => strict[0],
                                Node::Bit(bit, _) => strict[1 + usize::from(bit)],
                                Node::Var(_) | Node::Call(..) => strict == [true; 3],
                            };
                            todo.push(a);
                            todo.extend(needs_b.then_some(b));
                        }
                        _ => {}
                    }
                }
                false
            })
        };
        match suppose(true) {
            [true, true, true] => [true; 3],
            _ => suppose(false),
        }
    }

    pub fn plan_for(&mut self, f: u32) -> &mut Plan {
        &mut self.plans[f as usize]
    }

    /// The position of a call's leap, and the leap, unless this is the first
    /// time that it's wanted.
    pub fn get(&mut self, call: Call) -> Option<(usize, Leap)> {
        match self.index.find_or_add(&call, &self.known) {
            Some(i) => Some((i as usize, self.known[i as usize].leap)),
            None => {
                self.known.push(Known { call, leap: Leap::Wanted(1) });
                None
            }
        }
    }

    pub fn set(&mut self, i: usize, leap: Leap) {
        self.known[i].leap = leap;
    }

    /// Forgets all leaps if there are many.
    pub fn limit(&mut self) {
        if self.known.len() > 1 << 18 {
            self.known.clear();
            self.index.clear();
        }
    }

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

    /// Updates the leaps after a collection that `moved` each term.
    pub fn update(&mut self, moved: &Moved) {
        self.index.clear();
        for Known { call, leap } in std::mem::take(&mut self.known) {
            let to = |t| moved.get(t);
            let kept = |t| to(t).expect("a leap's terms are kept");
            let (Some(a), Some(b)) = (to(call.a), to(call.b)) else { continue };
            let leap = match leap {
                Leap::To(t) => Leap::To(kept(t)),
                Leap::Again(out, next) => Leap::Again(kept(out), kept(next)),
                leap => leap,
            };
            let call = Call { a, b, ..call };
            if self.index.find_or_add(&call, &self.known).is_none() {
                self.known.push(Known { call, leap });
            }
        }
    }
}
