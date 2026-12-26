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
use crate::leap::{Call, LENGTHS, Leap, Leaps, Part};
use crate::store::{Id, Moved, Node, Store};
#[cfg(verus_only)]
use crate::{language::*, proof::with_bits, rules::*, soundness::valid_functions, unfolding::*};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// A function's bodies: `[base, step0, step1]`.
pub type Def = [Id; 3];

/// Normal forms already found. Definitions never change, so an entry stays
/// right for the whole check.
#[verifier::external_body]
#[derive(Clone, Default)]
#[verifier::external_derive]
pub struct Memo {
    /// For calls `fN a b` of normal terms.
    calls: Table<(u32, Id, Id), Id>,
    /// For calls outside any body, so that a shared subterm of the term
    /// being normalized is evaluated once.
    terms: HashMap<Id, Id>,
    pub leaps: Leaps,
}

} // verus!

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

use Control::{Eval, Return};

verus! {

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
#[verifier::external_derive]
enum Arg {
    Value(Id),
    Lazy(usize),
}

/// Code to evaluate in an environment, or its normal form once evaluated.
#[derive(Clone, Copy)]
#[verifier::external_derive]
enum Thunk {
    Pending(Id, Env),
    Done(Id),
}

/// What to do with the next result.
enum Frame {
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

struct Machine<'a> {
    store: &'a mut Store,
    defs: &'a [Def],
    memo: &'a mut Memo,
    bindings: Vec<Bindings>,
    thunks: Vec<Thunk>,
    stack: Vec<Frame>,
    /// The terms whose leading bits the frames on the stack put in front of
    /// results.
    copies: Vec<Id>,
    /// The leap being made, if one is: its function and which length it has.
    /// Then `more` says that it got stuck on v1.
    making: Option<(u32, usize)>,
    more: bool,
    /// How many leaps are being made, each for one before.
    depth: u32,
    /// The terms v0 and v1.
    vars: [Id; 2],
    /// What the proof knows that the machine doesn't keep.
    #[cfg(verus_only)]
    known: Ghost<Known>,
}

/// What each thunk was made for, and what each frame waits for the normal form
/// of. The last one's value is for the frame before it, and the first one's is
/// for `goal`.
#[cfg(verus_only)]
struct Known {
    thunks: Seq<Term>,
    waiting: Seq<Term>,
    goal: Term,
}

/// The functions that some ids define.
pub open spec fn functions(store: Store, defs: Seq<Def>) -> Functions {
    defs.map_values(|d: Def| Definition {
        base: store.at(d[0]), step0: store.at(d[1]), step1: store.at(d[2]),
    })
}

pub open spec fn defs_ok(store: Store, defs: Seq<Def>) -> bool {
    &&& valid_functions(functions(store, defs))
    &&& forall|n: int| 0 <= n < defs.len() ==> {
        let d = #[trigger] defs[n];
        store.has(d[0]) && store.has(d[1]) && store.has(d[2])
    }
}

pub proof fn same_functions(store: Store, more: Store, defs: Seq<Def>)
    requires more.grew(store), defs_ok(store, defs),
    ensures defs_ok(more, defs), functions(more, defs) == functions(store, defs),
{
    assert forall|n: int| 0 <= n < defs.len() implies {
        let d = #[trigger] defs[n];
        more.has(d[0]) && more.has(d[1]) && more.has(d[2])
            && more.at(d[0]) == store.at(d[0]) && more.at(d[1]) == store.at(d[1])
            && more.at(d[2]) == store.at(d[2])
    } by {
        let d = defs[n];
        more.still(store, d[0]);
        more.still(store, d[1]);
        more.still(store, d[2]);
    }
    assert(functions(more, defs) =~= functions(store, defs));
}

/// Whether v is a normal form of t.
spec fn value_of(store: Store, fs: Functions, t: Term, v: Id) -> bool {
    store.has(v) && reaches(fs, t, store.at(v)) && settled(fs, store.at(v))
}

impl<'a> Machine<'a> {
    /// Its store, as it is now.
    spec fn at_store(self) -> Store {
        *self.store
    }

    spec fn fs(self) -> Functions {
        functions(*self.store, self.defs@)
    }

    /// The term that an argument stands for.
    spec fn argument(self, arg: Arg) -> Term {
        match arg {
            Arg::Value(v) => self.store.at(v),
            Arg::Lazy(i) => self.known@.thunks[i as int],
        }
    }

    /// The term that some code stands for.
    spec fn meaning(self, code: Id, env: Env) -> Term {
        match env {
            None => self.store.at(code),
            Some(e) => {
                let b = self.bindings@[e as int];
                subst(self.store.at(code), map![0u32 => self.store.at(b.v0), 1u32 => self.argument(b.v1)])
            }
        }
    }

    /// Whether an argument is a normal form, or one of the first n thunks.
    spec fn argument_ok(self, arg: Arg, n: int) -> bool {
        match arg {
            Arg::Value(v) => self.store.has(v) && settled(self.fs(), self.store.at(v)),
            Arg::Lazy(i) => i < n,
        }
    }

    spec fn thunk_ok(self, i: int) -> bool {
        let t = self.known@.thunks[i];
        match self.thunks@[i] {
            Thunk::Pending(code, env) => self.store.has(code)
                && env_in(env, self.bindings@.len() as int) && self.meaning(code, env) == t,
            Thunk::Done(v) => value_of(*self.store, self.fs(), t, v),
        }
    }

    spec fn bindings_ok(self, e: int) -> bool {
        let b = self.bindings@[e];
        &&& self.store.has(b.v0)
        &&& settled(self.fs(), self.store.at(b.v0))
        &&& self.argument_ok(b.v1, self.thunks@.len() as int)
    }

    /// Whether an argument only needs the first n thunks.
    spec fn argument_in(self, arg: Arg, n: int) -> bool {
        arg matches Arg::Lazy(i) ==> i < n
    }

    /// Whether the first bindings and thunks don't need any that come later.
    spec fn closed_at(self, bindings: int, thunks: int) -> bool {
        &&& forall|e: int| 0 <= e < bindings ==> self.argument_in(#[trigger] self.bindings@[e].v1, thunks)
        &&& forall|i: int| 0 <= i < thunks ==> thunk_in(#[trigger] self.thunks@[i], bindings)
    }

    /// Whether everything that the machine has is right, but for the stack.
    spec fn data_ok(self) -> bool {
        &&& self.store.ok()
        &&& defs_ok(*self.store, self.defs@)
        &&& self.known@.thunks.len() == self.thunks@.len()
        &&& forall|e: int| 0 <= e < self.bindings@.len() ==> #[trigger] self.bindings_ok(e)
        &&& forall|i: int| 0 <= i < self.thunks@.len() ==> #[trigger] self.thunk_ok(i)
    }

    fn new(store: &'a mut Store, defs: &'a [Def], memo: &'a mut Memo, vars: [Id; 2]) -> (m: Machine<'a>)
        requires old(store).ok(), defs_ok(*old(store), defs@),
        ensures m.data_ok(), m.at_store() == *old(store), m.defs@ == defs@, m.stack@.len() == 0,
    {
        Machine {
            store,
            defs,
            memo,
            bindings: Vec::new(),
            thunks: Vec::new(),
            stack: Vec::new(),
            copies: Vec::new(),
            making: None,
            more: false,
            depth: 0,
            vars,
            #[cfg(verus_only)]
            known: Ghost(Known { thunks: seq![], waiting: seq![], goal: Term::E }),
        }
    }

    /// Whether this is the same, but for more thunks and more in the store.
    spec fn extends(self, before: Machine<'a>) -> bool {
        &&& self.store.grew(*before.store)
        &&& self.defs@ == before.defs@
        &&& self.bindings@ == before.bindings@
        &&& self.stack@ == before.stack@
        &&& self.copies@ == before.copies@
        &&& self.known@.waiting == before.known@.waiting
        &&& self.known@.goal == before.known@.goal
        &&& before.thunks@.len() <= self.thunks@.len()
        &&& before.thunks@.len() <= self.known@.thunks.len()
        &&& self.thunks@.take(before.thunks@.len() as int) == before.thunks@
        &&& self.known@.thunks.take(before.thunks@.len() as int) == before.known@.thunks
    }

    /// Then what there was stands for the same terms.
    proof fn same_meaning(self, before: Machine<'a>, code: Id, env: Env)
        requires
            before.data_ok(), self.extends(before),
            before.store.has(code), env_in(env, before.bindings@.len() as int),
        ensures self.at_store().has(code), self.meaning(code, env) == before.meaning(code, env),
    {
        self.store.still(*before.store, code);
        if let Some(e) = env {
            assert(before.bindings_ok(e as int));
            let b = before.bindings@[e as int];
            self.store.still(*before.store, b.v0);
            match b.v1 {
                Arg::Value(v) => self.store.still(*before.store, v),
                Arg::Lazy(i) => {
                    let n = before.thunks@.len() as int;
                    assert(self.known@.thunks.take(n)[i as int] == self.known@.thunks[i as int]);
                }
            }
        }
    }

    /// And it is still right, whatever the new thunks are, if those are.
    proof fn still_ok(self, before: Machine<'a>)
        requires
            before.data_ok(), self.extends(before), self.store.ok(),
            self.known@.thunks.len() == self.thunks@.len(),
            forall|i: int| before.thunks@.len() <= i < self.thunks@.len() ==> #[trigger] self.thunk_ok(i),
        ensures self.data_ok(), self.fs() == before.fs(),
    {
        same_functions(*before.store, *self.store, self.defs@);
        assert forall|e: int| 0 <= e < self.bindings@.len() implies #[trigger] self.bindings_ok(e) by {
            assert(before.bindings_ok(e));
            let b = self.bindings@[e];
            self.store.still(*before.store, b.v0);
            if let Arg::Value(v) = b.v1 { self.store.still(*before.store, v); }
        }
        let n = before.thunks@.len() as int;
        assert forall|i: int| 0 <= i < self.thunks@.len() implies #[trigger] self.thunk_ok(i) by {
            if i < n {
                assert(before.thunk_ok(i));
                assert(self.thunks@.take(n)[i] == self.thunks@[i]);
                assert(self.known@.thunks.take(n)[i] == self.known@.thunks[i]);
                match self.thunks@[i] {
                    Thunk::Pending(code, env) => self.same_meaning(before, code, env),
                    Thunk::Done(v) => self.store.still(*before.store, v),
                }
            }
        }
    }

    /// Leaves code for later.
    fn delay(&mut self, code: Id, env: Env) -> (arg: Arg)
        requires
            old(self).data_ok(), old(self).store.has(code),
            env_in(env, old(self).bindings@.len() as int),
        ensures
            final(self).data_ok(), final(self).extends(*old(self)),
            final(self).argument_ok(arg, final(self).thunks@.len() as int),
            final(self).argument(arg) == old(self).meaning(code, env),
    {
        self.thunks.push(Thunk::Pending(code, env));
        proof {
            let before = *old(self);
            self.known@.thunks = self.known@.thunks.push(before.meaning(code, env));
            self.store.grew_nothing();
            assert(self.thunks@.take(before.thunks@.len() as int) =~= before.thunks@);
            assert(self.known@.thunks.take(before.thunks@.len() as int) =~= before.known@.thunks);
            self.same_meaning(before, code, env);
            assert forall|i: int| before.thunks@.len() <= i < self.thunks@.len()
                implies #[trigger] self.thunk_ok(i) by {
                assert(i == before.thunks@.len());
            }
            self.still_ok(before);
        }
        Arg::Lazy(self.thunks.len() - 1)
    }
}

impl<'a> Machine<'a> {
    /// What the next result has to be a normal form of.
    spec fn wanted(self) -> Term {
        self.wanted_by(self.stack@.len() as int)
    }

    /// The same if there were only the first k frames.
    spec fn wanted_by(self, k: int) -> Term {
        if k == 0 { self.known@.goal } else { self.known@.waiting[k - 1] }
    }

    /// What frame k gives, if w is what it waits for. For a normal form of w,
    /// this has the same normal form as what it gives.
    spec fn given(self, k: int, w: Term) -> Term {
        match self.stack@[k] {
            Frame::Copy(n) => with_bits(self.copied(k, n as int), w),
            Frame::Apply(f, b, env) => Term::Call(f, Box::new(w), Box::new(self.meaning(b, env))),
            Frame::Stuck(f, a) | Frame::Needed(f, a, _) =>
                Term::Call(f, Box::new(self.at_store().at(a)), Box::new(w)),
            Frame::Fill(_) | Frame::Leave { .. } | Frame::RememberTerm(_) => w,
        }
    }

    /// Where the terms that frame k copies bits from start in `copies`.
    spec fn copies_from(self, k: int) -> int
        decreases k,
    {
        if k <= 0 {
            0
        } else {
            self.copies_from(k - 1) + match self.stack@[k - 1] {
                Frame::Copy(n) => n as int,
                _ => 0,
            }
        }
    }

    /// The leading bits of the n terms that frame k copies them from.
    spec fn copied(self, k: int, n: int) -> Bits
        decreases n,
    {
        if n <= 0 {
            seq![]
        } else {
            let t = self.copies@[self.copies_from(k) + n - 1];
            self.copied(k, n - 1) + leading_bits(self.at_store().at(t))
        }
    }

    /// Whether a frame only needs the first bindings and thunks, and if it drops
    /// some, that what it leaves doesn't need those.
    spec fn frame_in(self, frame: Frame, bindings: int, thunks: int) -> bool {
        match frame {
            Frame::Apply(_, _, env) => env_in(env, bindings),
            Frame::Fill(i) => i < thunks,
            Frame::Leave { bindings: b, thunks: t, .. } =>
                b <= bindings && t <= thunks && self.closed_at(b as int, t as int),
            _ => true,
        }
    }

    /// Whether the ids in frame k are right.
    spec fn frame_has(self, k: int) -> bool {
        let s = self.at_store();
        match self.stack@[k] {
            Frame::Copy(_) | Frame::Leave { .. } => true,
            Frame::Apply(f, b, _) => f < self.defs@.len() && s.has(b),
            Frame::Stuck(f, a) => s.has(a) && settled(self.fs(), s.at(a))
                && !(s.at(a) is E) && !(s.at(a) is Bit),
            Frame::Needed(f, a, _) => f < self.defs@.len() && s.has(a) && settled(self.fs(), s.at(a)),
            Frame::Fill(i) => self.known@.waiting[k] == self.known@.thunks[i as int],
            Frame::RememberTerm(t) => s.has(t) && self.known@.waiting[k] == s.at(t),
        }
    }

    spec fn frame_ok(self, k: int) -> bool {
        &&& self.frame_has(k)
        &&& self.frame_in(self.stack@[k], self.bindings@.len() as int, self.thunks@.len() as int)
        &&& reaches(self.fs(), self.wanted_by(k), self.given(k, self.known@.waiting[k]))
        // Once a `Leave` drops things, no frame before it needs them.
        &&& self.stack@[k] matches Frame::Leave { bindings, thunks, .. } ==> forall|j: int| 0 <= j < k
            ==> self.frame_in(#[trigger] self.stack@[j], bindings as int, thunks as int)
    }

    spec fn stack_ok(self) -> bool {
        &&& self.known@.waiting.len() == self.stack@.len()
        &&& self.copies@.len() == self.copies_from(self.stack@.len() as int)
        &&& forall|k: int| 0 <= k < self.stack@.len() ==> #[trigger] self.frame_ok(k)
    }

    spec fn ok(self) -> bool {
        self.data_ok() && self.stack_ok()
    }

    /// Whether going on with this gives a normal form of what is wanted.
    spec fn goes_on(self, control: Control) -> bool {
        match control {
            Eval(code, env) => self.at_store().has(code) && env_in(env, self.bindings@.len() as int)
                && reaches(self.fs(), self.wanted(), self.meaning(code, env)),
            Return(v) => value_of(self.at_store(), self.fs(), self.wanted(), v),
        }
    }

    /// If one frame was added, the others mean the same.
    proof fn pushed(self, before: Machine<'a>, k: int)
        requires
            before.ok(), 0 <= k < before.stack@.len(),
            self.at_store() == before.at_store(), self.defs@ == before.defs@,
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.copies@ == before.copies@, self.known@.thunks == before.known@.thunks,
            self.known@.goal == before.known@.goal,
            self.stack@.len() > 0, self.stack@.drop_last() == before.stack@,
            self.known@.waiting.len() > 0, self.known@.waiting.drop_last() == before.known@.waiting,
        ensures self.frame_ok(k), self.copies_from(k + 1) == before.copies_from(k + 1),
        decreases k,
    {
        assert(before.frame_ok(k));
        assert(self.stack@[k] == before.stack@[k]);
        assert(self.known@.waiting[k] == before.known@.waiting[k]);
        if k > 0 {
            self.pushed(before, k - 1);
            assert(self.known@.waiting[k - 1] == before.known@.waiting[k - 1]);
        }
        assert forall|j: int| 0 <= j < k implies #[trigger] self.stack@[j] == before.stack@[j] by {}
        if let Frame::Copy(n) = self.stack@[k] { self.same_copied(before, k, n as int); }
    }

    proof fn same_copied(self, before: Machine<'a>, k: int, n: int)
        requires
            self.at_store() == before.at_store(), self.copies@ == before.copies@,
            self.copies_from(k) == before.copies_from(k),
        ensures self.copied(k, n) == before.copied(k, n),
        decreases n,
    {
        if n > 0 { self.same_copied(before, k, n - 1); }
    }

    /// A frame can be added if it's right itself, and what it gives is what was
    /// wanted. Then what it waits for is wanted. Copying bits is different, since
    /// that may only change the last frame.
    proof fn push_ok(self, before: Machine<'a>, frame: Frame, w: Term)
        requires
            before.ok(), !(frame is Copy),
            self.at_store() == before.at_store(), self.defs@ == before.defs@,
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.copies@ == before.copies@, self.known@.thunks == before.known@.thunks,
            self.known@.goal == before.known@.goal,
            self.stack@ == before.stack@.push(frame),
            self.known@.waiting == before.known@.waiting.push(w),
            self.frame_has(before.stack@.len() as int),
            self.frame_in(frame, self.bindings@.len() as int, self.thunks@.len() as int),
            reaches(self.fs(), before.wanted(), self.given(before.stack@.len() as int, w)),
            frame matches Frame::Leave { bindings, thunks, .. } ==> forall|j: int|
                0 <= j < before.stack@.len()
                    ==> self.frame_in(#[trigger] before.stack@[j], bindings as int, thunks as int),
        ensures self.ok(), self.wanted() == w, self.fs() == before.fs(),
    {
        let last = before.stack@.len() as int;
        assert(self.stack@.drop_last() =~= before.stack@);
        assert(self.known@.waiting.drop_last() =~= before.known@.waiting);
        assert forall|k: int| 0 <= k < self.stack@.len() implies #[trigger] self.frame_ok(k) by {
            if k < last {
                self.pushed(before, k);
            } else {
                assert forall|j: int| 0 <= j < k implies #[trigger] self.stack@[j] == before.stack@[j] by {}
            }
        }
        if last > 0 { self.pushed(before, last - 1); }
        assert(self.copies_from(last + 1) == self.copies_from(last));
        assert forall|e: int| 0 <= e < self.bindings@.len() implies #[trigger] self.bindings_ok(e) by {
            assert(before.bindings_ok(e));
        }
        assert forall|j: int| 0 <= j < self.thunks@.len() implies #[trigger] self.thunk_ok(j) by {
            assert(before.thunk_ok(j));
        }
    }

    /// Returns an argument's normal form, evaluating it first if need be.
    fn force(&mut self, arg: Arg) -> (control: Control)
        requires
            old(self).ok(),
            old(self).argument_ok(arg, old(self).thunks@.len() as int),
            reaches(old(self).fs(), old(self).wanted(), old(self).argument(arg)),
        ensures final(self).ok(), final(self).goes_on(control),
    {
        match arg {
            Arg::Value(v) => Return(v),
            Arg::Lazy(i) => {
                proof { assert(self.thunk_ok(i as int)); }
                match self.thunks[i] {
                    Thunk::Done(v) => {
                        proof {
                            reaches_further(self.fs(), self.wanted(), self.argument(arg), self.at_store().at(v));
                        }
                        Return(v)
                    }
                    Thunk::Pending(code, env) => {
                        self.stack.push(Frame::Fill(i));
                        proof {
                            let before = *old(self);
                            let t = before.known@.thunks[i as int];
                            self.known@.waiting = self.known@.waiting.push(t);
                            self.push_ok(before, Frame::Fill(i), t);
                            reaches_itself(self.fs(), t);
                        }
                        Eval(code, env)
                    }
                }
            }
        }
    }
}

/// The bits in front of a term.
spec fn leading_bits(t: Term) -> Bits
    decreases t,
{
    match t {
        Term::Bit(b, rest) => seq![b] + leading_bits(*rest),
        _ => seq![],
    }
}

/// Whether a thunk only needs the first n bindings.
spec fn thunk_in(thunk: Thunk, n: int) -> bool {
    thunk matches Thunk::Pending(_, env) ==> env_in(env, n)
}

/// Whether an environment is one of the first n bindings, or none.
spec fn env_in(env: Env, n: int) -> bool {
    env matches Some(e) ==> e < n
}

} // verus!

/// How to take the next step of a call.
enum Step {
    /// As usual.
    Unfold,
    /// Go on with this code, where v0 and v1 are these.
    Leap(Id, Id, Arg),
    /// The value has the leading bits of the first term, and then that of the
    /// same function of these.
    Again(Id, (Id, Arg)),
    /// There may be a leap, given the second argument's value.
    Need,
}

/// The most leaps to be making at once, and the most work to do for one.
const MOST_MAKING: u32 = 8;
const MOST_WORK: u32 = 1 << 14;

/// The normal form of `t`, unfolding calls of the functions in `defs`.
pub fn normalize(store: &mut Store, defs: &[Def], memo: &mut Memo, t: Id) -> Id {
    memo.leaps.plan(store, defs);
    let vars = [0, 1].map(|x| store.var(x));
    let mut m = Machine::new(store, defs, memo, vars);
    let mut control = Eval(t, None);
    loop {
        if let Some(v) = m.step(&mut control) {
            return v;
        }
    }
}

impl<'a> Machine<'a> {
    /// Goes on by one step, unless it's done. Then this gives the value.
    #[inline]
    fn step(&mut self, control: &mut Control) -> Option<Id> {
        #[cfg(test)]
        {
            self.memo.leaps.steps += 1;
        }
        *control = match *control {
            Eval(t, env) => self.eval(t, env),
            Return(v) => match self.stack.pop() {
                Some(frame) => self.resume(frame, v),
                None => return Some(v),
            },
        };
        None
    }

    fn eval(&mut self, t: Id, env: Env) -> Control {
        if self.store.is_literal(t) {
            return Return(t);
        }
        match (self.store.node(t), env) {
            (Node::Bit(..), _) => {
                self.copy(t);
                Eval(self.store.skip_bits(t), env)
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
    fn apply(&mut self, f: u32, mut a: Id, mut b: Arg, mut thunks: usize) -> Control {
        let plan = *self.memo.leaps.plan_for(f);
        if plan.copies {
            if let Node::Bit(..) = self.store.node(a) {
                self.copy(a);
                a = self.store.skip_bits(a);
            }
        }
        let [base, step0, step1] = self.defs[f as usize];
        // A leap may lead to the same function again, and so to another leap.
        // This is where a state machine written in Bloop runs. Only the first
        // call is looked up and remembered.
        let mut first = true;
        loop {
            let (body, v0, needs_b) = match self.store.node(a) {
                Node::E => (base, a, false),
                Node::Bit(false, rest) => (step0, rest, plan.strict[0]),
                Node::Bit(true, rest) => (step1, rest, plan.strict[1]),
                // The call is stuck, once its second argument is normal.
                Node::Var(_) | Node::Call(..) => {
                    self.more |= self.making.is_some() && self.store.node(a) == Node::Var(1);
                    self.stack.push(Frame::Stuck(f, a));
                    return self.force(b);
                }
            };
            let call = match b {
                Arg::Value(b) if first => Some((f, a, b)),
                _ => None,
            };
            if let Some(v) = call.and_then(|call| self.memo.calls.get(&call)) {
                return Return(v);
            }
            let (code, v0, v1) = match self.leap(f, a, b) {
                // To leap, it takes the value of b. Get that only if the body is
                // certain to need it as well.
                Step::Need if needs_b => {
                    self.stack.push(Frame::Needed(f, a, thunks));
                    return self.force(b);
                }
                Step::Unfold | Step::Need => (body, v0, b),
                Step::Leap(code, v0, v1) => (code, v0, v1),
                Step::Again(out, next) => {
                    self.remember(call, thunks);
                    self.copy(out);
                    (a, b) = next;
                    (first, thunks) = (false, self.thunks.len());
                    continue;
                }
            };
            self.remember(call, thunks);
            self.bindings.push(Bindings { v0, v1 });
            return Eval(code, Some(self.bindings.len() - 1));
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
                | [.., Frame::Leave { .. }, Frame::Copy(_)]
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
        for part in self.memo.leaps.plan_for(f).part[length].or_more() {
            let (top, below) = match (part, b) {
                (Part::Nothing, _) => (v1, b),
                (_, Arg::Lazy(_)) => return Step::Need,
                (Part::Front, Arg::Value(b)) => match self.store.split_at(b, 8, v1) {
                    Some((top, below)) => (top, Arg::Value(below)),
                    None => continue,
                },
                (Part::Whole, Arg::Value(whole)) if self.store.is_closed(whole) => (whole, b),
                (Part::Whole, _) => return Step::Unfold,
            };
            let call = Call { f, a: bits, b: top };
            let Some((i, mut leap)) = self.memo.leaps.get(call) else { return Step::Unfold };
            if let Leap::Wanted(times) = leap {
                let times = times + 1;
                if self.depth == MOST_MAKING || times < part.enough() {
                    self.memo.leaps.set(i, Leap::Wanted(times));
                    return Step::Unfold;
                }
                let made = self.make(call, length);
                self.memo.leaps.set(i, made);
                leap = made;
                if let (Leap::More, Part::Nothing) = (leap, part) {
                    self.memo.leaps.plan_for(f).part[length] = Part::Front;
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
                    // The next one needs its value, but may not be certain to.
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

    /// Makes a leap: normalizes the call, as far as its variables allow.
    fn make(&mut self, call: Call, length: usize) -> Leap {
        let mut m = Machine::new(self.store, self.defs, self.memo, self.vars);
        m.making = Some((call.f, length));
        m.depth = self.depth + 1;
        let mut control = m.apply(call.f, call.a, Arg::Value(call.b), 0);
        for work in 0..MOST_WORK {
            if m.more {
                return Leap::More;
            }
            if let Some(v) = m.step(&mut control) {
                if !self.store.shares_nothing(v) {
                    break;
                }
                self.memo.leaps.plan_for(call.f).made(length, work);
                return self.again(call.f, v).unwrap_or(Leap::To(v));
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
                let head = self.store.skip_bits(code);
                if let Node::Var(_) = self.store.node(head) {
                    if let Arg::Value(v) = self.suspend(head, env) {
                        return Arg::Value(self.store.copy_bits(code, v));
                    }
                }
                self.delay(code, env)
            }
            _ => self.delay(code, env),
        }
    }
}
