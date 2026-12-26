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

use crate::leap::{LENGTHS, Leap, Leaps, Part};
use crate::store::{Call, Id, Moved, Node, Store};
use crate::table::Table;
#[cfg(verus_only)]
use crate::{language::*, proof::with_bits, rules::*, soundness::valid_functions, unfolding::*};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

use Control::{Eval, Return};

verus! {

/// A function's bodies: `[base, step0, step1]`.
pub type Def = [Id; 3];

/// Normal forms already found. Definitions never change, so an entry stays
/// right for the whole check.
#[derive(Clone, Default)]
#[verifier::external_derive]
pub struct Memo {
    /// For calls `fN a b` of normal terms.
    calls: Table<Call, Id>,
    /// For calls outside any body, so that a shared subterm of the term
    /// being normalized is evaluated once.
    terms: Table<Id, Id>,
    pub leaps: Leaps,
}

impl Memo {
    pub closed spec fn tables_ok(self) -> bool {
        self.calls.ok() && self.terms.ok()
    }

    /// Whether every normal form in this is right.
    pub closed spec fn ok(self, store: Store, fs: Functions) -> bool {
        &&& self.calls.ok()
        &&& self.terms.ok()
        &&& forall|call: Call, v: Id| #[trigger] self.calls.has(call, v)
            ==> call_known(store, fs, call, v)
        &&& forall|t: Id, v: Id| #[trigger] self.terms.has(t, v) ==> term_known(store, fs, t, v)
    }

    /// It stays right when the store grows.
    proof fn still(self, store: Store, more: Store, fs: Functions)
        requires self.ok(store, fs), more.grew(store),
        ensures self.ok(more, fs),
    {
        assert forall|call: Call, v: Id| #[trigger] self.calls.has(call, v)
            implies call_known(more, fs, call, v) by {
            more.still(store, call.a);
            more.still(store, call.b);
            more.still(store, v);
        }
        assert forall|t: Id, v: Id| #[trigger] self.terms.has(t, v)
            implies term_known(more, fs, t, v) by {
            more.still(store, t);
            more.still(store, v);
        }
    }

    /// Forgets the normal forms of calls if there are many. Those of short
    /// strings would otherwise pile up forever, since a collection keeps them.
    /// This is only for between normalizations: one may rely on remembering
    /// its own calls to finish in reasonable time.
    pub fn limit(&mut self)
        ensures forall|store: Store, fs: Functions| old(self).ok(store, fs)
            ==> #[trigger] final(self).ok(store, fs),
    {
        if self.calls.len() > 1 << 16 {
            self.calls.clear();
        }
        limit_leaps(&mut self.leaps);
    }

    /// Updates the memo after a collection that `moved` each term, dropping
    /// what it knew about terms that are gone.
    pub fn update(&mut self, moved: &Moved)
        requires old(self).tables_ok(),
        ensures forall|before: Store, now: Store, fs: Functions|
            #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                ==> final(self).ok(now, fs),
    {
        let (keys, values) = self.calls.take();
        let mut i = 0;
        while i < keys.len()
            invariant
                self.calls.ok(), self.terms == old(self).terms, i <= keys@.len(),
                keys@.len() == values@.len(),
                forall|k: int| 0 <= k < keys@.len()
                    ==> old(self).calls.has(#[trigger] keys@[k], values@[k]),
                forall|before: Store, now: Store, fs: Functions, call: Call, v: Id|
                    #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                        && #[trigger] self.calls.has(call, v) ==> call_known(now, fs, call, v),
            decreases keys@.len() - i,
        {
            let (call, v) = (keys[i], values[i]);
            proof { assert(old(self).calls.has(keys@[i as int], values@[i as int])); }
            if let (Some(a), Some(b), Some(v)) = (moved.get(call.a), moved.get(call.b), moved.get(v)) {
                self.calls.insert(Call { f: call.f, a, b }, v);
            }
            i += 1;
        }
        let (keys, values) = self.terms.take();
        let mut i = 0;
        while i < keys.len()
            invariant
                self.calls.ok(), self.terms.ok(), i <= keys@.len(),
                keys@.len() == values@.len(),
                forall|k: int| 0 <= k < keys@.len()
                    ==> old(self).terms.has(#[trigger] keys@[k], values@[k]),
                forall|before: Store, now: Store, fs: Functions, call: Call, v: Id|
                    #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                        && #[trigger] self.calls.has(call, v) ==> call_known(now, fs, call, v),
                forall|before: Store, now: Store, fs: Functions, t: Id, v: Id|
                    #[trigger] old(self).ok(before, fs) && #[trigger] moved.ok(before, now)
                        && #[trigger] self.terms.has(t, v) ==> term_known(now, fs, t, v),
            decreases keys@.len() - i,
        {
            proof { assert(old(self).terms.has(keys@[i as int], values@[i as int])); }
            if let (Some(t), Some(v)) = (moved.get(keys[i]), moved.get(values[i])) {
                self.terms.insert(t, v);
            }
            i += 1;
        }
        update_leaps(&mut self.leaps, moved);
    }
}

spec fn call_known(store: Store, fs: Functions, call: Call, v: Id) -> bool {
    let (a, b) = (store.at(call.a), store.at(call.b));
    store.has(call.a) && store.has(call.b)
        && value_of(store, fs, Term::Call(call.f, Box::new(a), Box::new(b)), v)
}

spec fn term_known(store: Store, fs: Functions, t: Id, v: Id) -> bool {
    store.has(t) && value_of(store, fs, store.at(t), v)
}

// Leaps aren't checked yet, and nothing is said about them.

#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLeaps(Leaps);

#[verifier::external_body]
fn limit_leaps(leaps: &mut Leaps) {
    leaps.limit();
}

#[verifier::external_body]
fn update_leaps(leaps: &mut Leaps, moved: &Moved) {
    leaps.update(moved);
}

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
#[derive(Clone, Copy)]
#[verifier::external_derive]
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
    Leave { bindings: usize, thunks: usize, call: Option<Call> },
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
    /// What the next call of `copy` leaves wanted.
    then: Term,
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

    /// Whether some code can be evaluated: it calls functions that there are, and
    /// has no variables but those of a body, if it's from one.
    spec fn code_ok(self, code: Id, env: Env) -> bool {
        let t = self.at_store().at(code);
        &&& self.at_store().has(code)
        &&& valid_term(t, self.defs@.len())
        &&& env_in(env, self.bindings@.len() as int)
        &&& env is Some ==> only_v0_v1(t)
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
            Thunk::Pending(code, env) => self.code_ok(code, env) && self.meaning(code, env) == t,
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
        &&& self.memo.ok(*self.store, self.fs())
        &&& self.known@.thunks.len() == self.thunks@.len()
        &&& forall|e: int| 0 <= e < self.bindings@.len() ==> #[trigger] self.bindings_ok(e)
        &&& forall|i: int| 0 <= i < self.thunks@.len() ==> #[trigger] self.thunk_ok(i)
    }

    fn new(store: &'a mut Store, defs: &'a [Def], memo: &'a mut Memo, vars: [Id; 2]) -> (m: Machine<'a>)
        requires
            old(store).ok(), defs_ok(*old(store), defs@),
            old(memo).ok(*old(store), functions(*old(store), defs@)),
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
            known: Ghost(Known { thunks: seq![], waiting: seq![], goal: Term::E, then: Term::E }),
        }
    }

    /// Whether this is the same, but for more thunks and more in the store.
    spec fn extends(self, before: Machine<'a>) -> bool {
        &&& self.store.grew(*before.store)
        &&& self.memo == before.memo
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
            before.data_ok(), self.extends(before), before.code_ok(code, env),
        ensures self.code_ok(code, env), self.meaning(code, env) == before.meaning(code, env),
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
        self.memo.still(*before.store, *self.store, self.fs());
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
            old(self).data_ok(), old(self).code_ok(code, env),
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
            Frame::Apply(f, b, env) => f < self.defs@.len() && self.code_ok(b, env),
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
            Eval(code, env) => self.code_ok(code, env)
                && reaches(self.fs(), self.wanted(), self.meaning(code, env)),
            Return(v) => value_of(self.at_store(), self.fs(), self.wanted(), v),
        }
    }

    /// Whether only the stack, and what it copies, may have changed at the end.
    spec fn same_data(self, before: Machine<'a>) -> bool {
        &&& self.at_store() == before.at_store()
        &&& self.defs@ == before.defs@
        &&& self.memo == before.memo
        &&& self.bindings@ == before.bindings@
        &&& self.thunks@ == before.thunks@
        &&& self.known@.thunks == before.known@.thunks
        &&& self.known@.goal == before.known@.goal
        &&& before.copies@.len() <= self.copies@.len()
        &&& self.copies@.take(before.copies@.len() as int) == before.copies@
    }

    proof fn copies_from_grows(self, j: int, k: int)
        requires 0 <= j <= k,
        ensures 0 <= self.copies_from(j) <= self.copies_from(k),
        decreases k,
    {
        if j < k { self.copies_from_grows(j, k - 1); }
        if j == k && j > 0 { self.copies_from_grows(j - 1, k - 1); }
    }

    /// Then the first k frames mean the same, if they are.
    proof fn same_frames(self, before: Machine<'a>, k: int)
        requires
            before.stack_ok(), self.same_data(before),
            0 <= k <= before.stack@.len(), k <= self.stack@.len(), k <= self.known@.waiting.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] self.stack@[j] == before.stack@[j],
            forall|j: int| 0 <= j < k ==> #[trigger] self.known@.waiting[j] == before.known@.waiting[j],
        ensures
            self.copies_from(k) == before.copies_from(k),
            self.wanted_by(k) == before.wanted_by(k),
            forall|j: int| 0 <= j < k ==> #[trigger] self.frame_ok(j),
        decreases k,
    {
        if k > 0 {
            let j = k - 1;
            self.same_frames(before, j);
            assert(before.frame_ok(j));
            assert(self.stack@[j] == before.stack@[j]);
            assert(self.known@.waiting[j] == before.known@.waiting[j]);
            if let Frame::Copy(n) = self.stack@[j] {
                before.copies_from_grows(k, before.stack@.len() as int);
                before.copies_from_grows(0, j);
                self.same_copied(before, j, n as int);
            }
        }
    }

    proof fn same_copied(self, before: Machine<'a>, k: int, n: int)
        requires
            self.same_data(before), self.copies_from(k) == before.copies_from(k),
            0 <= before.copies_from(k), before.copies_from(k) + n <= before.copies@.len(),
        ensures self.copied(k, n) == before.copied(k, n),
        decreases n,
    {
        if n > 0 {
            self.same_copied(before, k, n - 1);
            let i = before.copies_from(k) + n - 1;
            assert(self.copies@.take(before.copies@.len() as int)[i] == self.copies@[i]);
        }
    }

    proof fn same_data_ok(self, before: Machine<'a>)
        requires before.data_ok(), self.same_data(before),
        ensures self.data_ok(), self.fs() == before.fs(),
    {
        assert forall|e: int| 0 <= e < self.bindings@.len() implies #[trigger] self.bindings_ok(e) by {
            assert(before.bindings_ok(e));
        }
        assert forall|j: int| 0 <= j < self.thunks@.len() implies #[trigger] self.thunk_ok(j) by {
            assert(before.thunk_ok(j));
        }
    }

    /// If nothing changed but what `then` says, all is still right.
    proof fn same_ok(self, before: Machine<'a>)
        requires
            before.ok(), self.same_data(before), self.copies@ == before.copies@,
            self.stack@ == before.stack@, self.known@.waiting == before.known@.waiting,
        ensures
            self.ok(), self.fs() == before.fs(), self.wanted() == before.wanted(),
    {
        self.same_data_ok(before);
        self.same_frames(before, before.stack@.len() as int);
    }

    /// A frame can be added if it's right itself, and what it gives is what was
    /// wanted. Then what it waits for is wanted. Copying bits is different, since
    /// that may only change the last frame.
    proof fn push_ok(self, before: Machine<'a>, frame: Frame, w: Term)
        requires
            before.ok(), !(frame is Copy),
            self.same_data(before), self.copies@ == before.copies@,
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
        self.same_frames(before, last);
        self.same_data_ok(before);
        assert(self.stack@[last] == frame && self.known@.waiting[last] == w);
        assert forall|j: int| 0 <= j < last implies #[trigger] self.stack@[j] == before.stack@[j] by {}
        assert(self.frame_ok(last));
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
                            assert(self.copies@.take(before.copies@.len() as int) =~= before.copies@);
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

impl<'a> Machine<'a> {
    /// Puts the leading bits of `t` in front of the next result.
    fn copy(&mut self, t: Id)
        requires
            old(self).ok(), old(self).at_store().has(t),
            reaches(old(self).fs(), old(self).wanted(),
                with_bits(leading_bits(old(self).at_store().at(t)), old(self).known@.then)),
        ensures
            final(self).ok(), final(self).wanted() == old(self).known@.then,
            final(self).same_data(*old(self)),
    {
        let ghost (before, w) = (*self, self.known@.then);
        self.copies.push(t);
        let count = self.stack.len();
        let mut n = 0;
        if count > 0 {
            if let Frame::Copy(m) = self.stack[count - 1] {
                n = m;
            }
        }
        if n > 0 && n < usize::MAX {
            self.stack[count - 1] = Frame::Copy(n + 1);
            proof { self.known@.waiting = self.known@.waiting.drop_last().push(w); }
        } else {
            self.stack.push(Frame::Copy(1));
            proof { self.known@.waiting = self.known@.waiting.push(w); }
        }
        proof {
            let last = self.stack@.len() - 1;
            let (lead, n) = (leading_bits(self.at_store().at(t)), n as int);
            assert(self.copies@.take(before.copies@.len() as int) =~= before.copies@);
            self.same_frames(before, last);
            self.same_data_ok(before);
            if n > 0 && n < usize::MAX {
                assert(before.frame_ok(last));
                before.copies_from_grows(0, last);
                self.same_copied(before, last, n);
                let bits = before.copied(last, n);
                assert(self.copied(last, n + 1) == bits + lead);
                crate::store::bits_twice(bits, lead, w);
                reaches_after_bits(self.fs(), bits, before.known@.waiting[last], with_bits(lead, w));
                reaches_further(self.fs(), self.wanted_by(last),
                    with_bits(bits, before.known@.waiting[last]), with_bits(bits + lead, w));
            } else {
                assert(self.copied(last, 0) + lead =~= lead);
                assert(self.copied(last, 1) == lead);
            }
            assert(self.frame_ok(last));
            assert(self.copies_from(last + 1) == self.copies@.len());
        }
    }

    /// What code with leading bits stands for.
    proof fn bits_then(self, t: Id, head: Id, env: Env)
        requires self.code_ok(t, env), self.at_store().is_head(t, head),
        ensures
            self.code_ok(head, env),
            self.meaning(t, env)
                == with_bits(leading_bits(self.at_store().at(t)), self.meaning(head, env)),
    {
        let s = self.at_store();
        let bits = choose|bits: Bits| s.at(t) == #[trigger] with_bits(bits, s.at(head));
        leading_bits_are(bits, s.at(head));
        valid_after_bits(bits, s.at(head), self.defs@.len());
        if let Some(e) = env {
            let b = self.bindings@[e as int];
            crate::proof::subst_with_bits(bits, s.at(head),
                map![0u32 => s.at(b.v0), 1u32 => self.argument(b.v1)]);
        }
    }

    fn eval(&mut self, t: Id, env: Env) -> (control: Control)
        requires old(self).ok(), old(self).goes_on(Eval(t, env)),
        ensures final(self).ok(), final(self).goes_on(control),
    {
        let ghost (before, here, whole) = (*self, self.at_store().at(t), self.meaning(t, env));
        if self.store.is_literal(t) {
            proof {
                literal_is_settled(self.fs(), here);
                if let Some(e) = env {
                    let b = self.bindings@[e as int];
                    crate::proof::subst_closed(here,
                        map![0u32 => self.at_store().at(b.v0), 1u32 => self.argument(b.v1)]);
                }
            }
            return Return(t);
        }
        proof {
            if let Some(e) = env { assert(self.bindings_ok(e as int)); }
        }
        match (self.store.node(t), env) {
            (Node::Bit(..), _) => {
                let head = self.store.skip_bits(t);
                proof {
                    assert(self.copies@.take(before.copies@.len() as int) =~= before.copies@);
                    self.bits_then(t, head, env);
                    self.known@.then = self.meaning(head, env);
                    self.same_ok(before);
                }
                self.copy(t);
                proof { reaches_itself(self.fs(), self.wanted()); }
                Eval(head, env)
            }
            (Node::Call(f, a, b), _) => {
                if env.is_none() {
                    if let Some(v) = self.memo.terms.get(&t) {
                        proof {
                            assert(term_known(self.at_store(), self.fs(), t, v));
                            reaches_further(self.fs(), self.wanted(), here, self.at_store().at(v));
                        }
                        return Return(v);
                    }
                    self.stack.push(Frame::RememberTerm(t));
                    proof {
                        self.known@.waiting = self.known@.waiting.push(here);
                        assert(self.copies@.take(before.copies@.len() as int) =~= before.copies@);
                        self.push_ok(before, Frame::RememberTerm(t), here);
                        reaches_itself(self.fs(), here);
                    }
                }
                let ghost middle = *self;
                self.stack.push(Frame::Apply(f, b, env));
                proof {
                    let w = self.meaning(a, env);
                    self.known@.waiting = self.known@.waiting.push(w);
                    assert(self.copies@.take(middle.copies@.len() as int) =~= middle.copies@);
                    assert(self.given(middle.stack@.len() as int, w) == whole);
                    self.push_ok(middle, Frame::Apply(f, b, env), w);
                    reaches_itself(self.fs(), w);
                }
                Eval(a, env)
            }
            (Node::Var(x), Some(env)) => if x == 0 {
                Return(self.bindings[env].v0)
            } else {
                self.force(self.bindings[env].v1)
            },
            (Node::Var(_), None) | (Node::E, _) => Return(t),
        }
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
                Arg::Value(b) if first => Some(Call { f, a, b }),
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

    /// Like `leave`, and remembers the value as that of `call`, if there is one.
    fn remember(&mut self, call: Option<Call>, thunks: usize) {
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
