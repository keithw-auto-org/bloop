//! Leaps: what a call does with the next few bits of its first argument,
//! whatever comes after them.
//!
//! `fN 01100101.v0 B` can often be unfolded eight times without knowing v0.
//! What it becomes then is true of any v0, so it can be remembered, and used
//! whenever those bits come up again. That is all a leap is: the normal form
//! of a call that has variables for the parts it didn't need.

use crate::hash::Index;
use crate::store::{Id, Moved, Store};
use std::borrow::Borrow;

/// The lengths of leaps, in bits. A long one is made from short ones.
pub const LENGTHS: [u32; 2] = [1, 8];

/// How much a leap takes of the call's second argument: nothing, its first
/// eight bits, or everything.
pub const PARTS: u8 = 3;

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
    /// It was wanted once. If it is wanted again, it is worth making.
    Wanted,
    /// Its normal form.
    To(Id),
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
    pub part: [u8; LENGTHS.len()],
    /// How many short leaps were made, and how much work they save together.
    short: (u32, u32),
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
}

impl Leaps {
    /// Plans for the functions defined since the last time.
    pub fn plan(&mut self, store: &Store, defs: &[[Id; 3]]) {
        for (n, [_, step0, step1]) in defs.iter().enumerate().skip(self.plans.len()) {
            // How often each step calls its own function. Twice could be the
            // same call twice, and a leap would double that for every bit.
            let own = [step0, step1].map(|&body| store.count_calls(body, n as u32));
            let once = own.iter().all(|&n| n <= 1) && own.contains(&1);
            let shortest = if once { 0 } else { LENGTHS.len() };
            #[cfg(test)]
            let shortest = if self.off { LENGTHS.len() } else { shortest };
            self.plans.push(Plan { shortest, part: [0; LENGTHS.len()], short: (0, 0) });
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
                self.known.push(Known { call, leap: Leap::Wanted });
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
        self.known.iter().flat_map(|known| match known.leap {
            Leap::Wanted => [None; 3],
            Leap::To(to) => [Some(known.call.a), Some(known.call.b), Some(to)],
            Leap::More => [Some(known.call.a), Some(known.call.b), None],
        }).flatten()
    }

    /// Updates the leaps after a collection that `moved` each term.
    pub fn update(&mut self, moved: &Moved) {
        self.index.clear();
        for Known { call, leap } in std::mem::take(&mut self.known) {
            let to = |t| moved.get(t);
            let (Some(a), Some(b)) = (to(call.a), to(call.b)) else { continue };
            let leap = match leap {
                Leap::To(t) => Leap::To(to(t).expect("a leap's terms are kept")),
                leap => leap,
            };
            let call = Call { a, b, ..call };
            if self.index.find_or_add(&call, &self.known).is_none() {
                self.known.push(Known { call, leap });
            }
        }
    }
}
