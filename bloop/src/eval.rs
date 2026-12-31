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
use crate::table::{Key, Recent, Table};
#[cfg(verus_only)]
use crate::{language::*, proof::with_bits, leap::*, rules::*, soundness::valid_functions, store::no_variables, unfolding::*};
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
    /// For calls `fN a b` of normal terms. Going over a long string makes very many, most
    /// of which never come again, so this only has recent ones.
    calls: Recent<Call, Id>,
    /// For calls outside any body, so that a shared subterm of the term
    /// being normalized is evaluated once.
    terms: Table<Id, Id>,
    pub leaps: Leaps,
}

impl Memo {
    pub fn new() -> (memo: Memo)
        ensures forall|store: Store, fs: Functions| #[trigger] memo.ok(store, fs),
    {
        Memo { calls: Recent::new(), terms: Table::new(), leaps: Leaps::new() }
    }

    pub closed spec fn tables_ok(self) -> bool {
        self.calls.ok() && self.terms.ok() && self.leaps.tables_ok()
    }

    /// Whether every normal form in this is right.
    pub closed spec fn ok(self, store: Store, fs: Functions) -> bool {
        &&& self.calls.ok()
        &&& self.terms.ok()
        &&& self.leaps.ok(store, fs)
        &&& forall|call: Call, v: Id| #[trigger] self.calls.has(call, v)
            ==> call_known(store, fs, call, v)
        &&& forall|t: Id, v: Id| #[trigger] self.terms.has(t, v) ==> term_known(store, fs, t, v)
    }

    /// It stays right when the store grows.
    pub proof fn still(self, store: Store, more: Store, fs: Functions)
        requires self.ok(store, fs), more.grew(store),
        ensures self.ok(more, fs),
    {
        self.leaps.still(store, more, fs);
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

    pub proof fn ok_tables(self, store: Store, fs: Functions)
        requires self.ok(store, fs),
        ensures self.tables_ok(),
    {
        self.leaps.ok_tables(store, fs);
    }

    /// It stays right when there are more functions, since nothing in it calls one
    /// that wasn't there.
    pub proof fn with_more(self, store: Store, fs: Functions, more: Functions)
        requires self.ok(store, fs), has_more(more, fs),
        ensures self.ok(store, more),
    {
        self.leaps.more_functions_ok(store, fs, more);
        assert forall|call: Call, v: Id| #[trigger] self.calls.has(call, v)
            implies call_known(store, more, call, v) by {
            assert(call_known(store, fs, call, v));
            reaches_with_more(fs, more, call_term(store, call), store.at(v));
            settled_with_more(fs, more, store.at(v));
            crate::soundness::more_functions(store.at(v), fs.len(), more.len());
        }
        assert forall|t: Id, v: Id| #[trigger] self.terms.has(t, v)
            implies term_known(store, more, t, v) by {
            assert(term_known(store, fs, t, v));
            reaches_with_more(fs, more, store.at(t), store.at(v));
            settled_with_more(fs, more, store.at(v));
            crate::soundness::more_functions(store.at(v), fs.len(), more.len());
        }
    }

    /// Forgets leaps if there are many, and makes less room for calls if one
    /// normalization needed much.
    pub fn limit(&mut self)
        requires old(self).tables_ok(),
        ensures forall|store: Store, fs: Functions| old(self).ok(store, fs)
            ==> #[trigger] final(self).ok(store, fs),
    {
        self.leaps.limit();
        self.calls.restart();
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
                self.calls.ok(), self.terms == old(self).terms, self.leaps == old(self).leaps,
                i <= keys@.len(),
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
                self.calls.ok(), self.terms.ok(), self.leaps == old(self).leaps, i <= keys@.len(),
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
        self.leaps.update(moved);
    }
}

spec fn call_known(store: Store, fs: Functions, call: Call, v: Id) -> bool {
    let (a, b) = (store.at(call.a), store.at(call.b));
    store.has(call.a) && store.has(call.b) && valid_term(store.at(v), fs.len())
        && value_of(store, fs, Term::Call(call.f, Box::new(a), Box::new(b)), v)
}

spec fn term_known(store: Store, fs: Functions, t: Id, v: Id) -> bool {
    store.has(t) && valid_term(store.at(v), fs.len()) && value_of(store, fs, store.at(t), v)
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
    Needed(u32, Id, usize, usize),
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

    /// What its references will leave behind. This never changes, which says that
    /// they are always to the same store and memo.
    #[verifier::prophetic]
    spec fn end(self) -> (Store, Memo) {
        (*final(self.store), *final(self.memo))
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
        &&& self.vars_ok()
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
            old(store).has(vars[0]), old(store).at(vars[0]) == Term::Var(0), vars[0].word() == 1,
            old(store).has(vars[1]), old(store).at(vars[1]) == Term::Var(1), vars[1].word() == 1,
        ensures
            m.end() == (*final(store), *final(memo)),
            m.data_ok(), m.stack_ok(), m.at_store() == *old(store), m.defs@ == defs@,
            m.stack@.len() == 0, m.bindings@.len() == 0, m.thunks@.len() == 0,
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

    /// Whether this is the same, but for more thunks, bindings and terms.
    #[verifier::prophetic]
    spec fn extends(self, before: Machine<'a>) -> bool {
        &&& self.store.grew(*before.store)
        &&& self.end() == before.end()
        &&& self.defs@ == before.defs@
        &&& self.vars == before.vars
        &&& before.bindings@.len() <= self.bindings@.len()
        &&& self.bindings@.take(before.bindings@.len() as int) == before.bindings@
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
            assert(self.bindings@.take(before.bindings@.len() as int)[e as int] == b);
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
            self.memo.ok(*self.store, before.fs()),
            forall|e: int| before.bindings@.len() <= e < self.bindings@.len()
                ==> #[trigger] self.bindings_ok(e),
            self.known@.thunks.len() == self.thunks@.len(),
            forall|i: int| before.thunks@.len() <= i < self.thunks@.len() ==> #[trigger] self.thunk_ok(i),
        ensures self.data_ok(), self.fs() == before.fs(),
    {
        same_functions(*before.store, *self.store, self.defs@);
        self.store.still(*before.store, self.vars[0]);
        self.store.still(*before.store, self.vars[1]);
        assert forall|e: int| 0 <= e < self.bindings@.len() implies #[trigger] self.bindings_ok(e) by {
            if e < before.bindings@.len() {
                assert(before.bindings_ok(e));
                let b = before.bindings@[e];
                assert(self.bindings@.take(before.bindings@.len() as int)[e] == b);
                self.store.still(*before.store, b.v0);
                if let Arg::Value(v) = b.v1 { self.store.still(*before.store, v); }
            }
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
            final(self).memo == old(self).memo, final(self).vars == old(self).vars,
            final(self).bindings@ == old(self).bindings@,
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
            assert(self.bindings@.take(before.bindings@.len() as int) =~= before.bindings@);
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
            Frame::Stuck(f, a) | Frame::Needed(f, a, _, _) =>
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
            Frame::Leave { bindings: b, thunks: t, .. } | Frame::Needed(_, _, b, t) =>
                b <= bindings && t <= thunks && self.closed_at(b as int, t as int),
            _ => true,
        }
    }

    /// Whether the ids in frame k are right.
    spec fn frame_has(self, k: int) -> bool {
        let s = self.at_store();
        match self.stack@[k] {
            Frame::Copy(_) | Frame::Leave { call: None, .. } => true,
            Frame::Apply(f, b, env) => f < self.defs@.len() && self.code_ok(b, env),
            Frame::Stuck(f, a) => s.has(a) && settled(self.fs(), s.at(a))
                && !(s.at(a) is E) && !(s.at(a) is Bit),
            Frame::Needed(f, a, _, _) => f < self.defs@.len() && s.has(a) && settled(self.fs(), s.at(a)),
            Frame::Leave { call: Some(call), .. } => s.has(call.a) && s.has(call.b)
                && reaches(self.fs(), call_term(s, call), self.known@.waiting[k]),
            Frame::Fill(i) => self.known@.waiting[k] == self.known@.thunks[i as int],
            Frame::RememberTerm(t) => s.has(t) && self.known@.waiting[k] == s.at(t),
        }
    }

    spec fn frame_ok(self, k: int) -> bool {
        &&& self.frame_has(k)
        &&& self.frame_in(self.stack@[k], self.bindings@.len() as int, self.thunks@.len() as int)
        &&& reaches(self.fs(), self.wanted_by(k), self.given(k, self.known@.waiting[k]))
        // Once this drops things, no frame before it needs them.
        &&& mark(self.stack@[k]) matches Some((b, t)) ==> self.first_in(k, b as int, t as int)
    }

    /// Whether the first k frames only need these bindings and thunks.
    spec fn first_in(self, k: int, bindings: int, thunks: int) -> bool {
        forall|j: int| 0 <= j < k ==> self.frame_in(#[trigger] self.stack@[j], bindings, thunks)
    }

    /// Whether a new frame may drop all but the first bindings and thunks.
    spec fn may_drop(self, bindings: int, thunks: int) -> bool {
        &&& bindings <= self.bindings@.len()
        &&& thunks <= self.thunks@.len()
        &&& self.closed_at(bindings, thunks)
        &&& self.first_in(self.stack@.len() as int, bindings, thunks)
    }

    /// Everything only needs what there is.
    proof fn may_drop_nothing(self)
        requires self.ok(),
        ensures self.may_drop(self.bindings@.len() as int, self.thunks@.len() as int),
    {
        assert forall|e: int| 0 <= e < self.bindings@.len() implies
            self.argument_in(#[trigger] self.bindings@[e].v1, self.thunks@.len() as int) by {
            assert(self.bindings_ok(e));
        }
        assert forall|i: int| 0 <= i < self.thunks@.len() implies
            thunk_in(#[trigger] self.thunks@[i], self.bindings@.len() as int) by {
            assert(self.thunk_ok(i));
        }
        assert forall|j: int| 0 <= j < self.stack@.len() implies self.frame_in(
            #[trigger] self.stack@[j], self.bindings@.len() as int, self.thunks@.len() as int) by {
            assert(self.frame_ok(j));
        }
    }

    spec fn stack_ok(self) -> bool {
        &&& forall|i: int| 0 <= i < self.copies@.len() ==> self.at_store().has(#[trigger] self.copies@[i])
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
    #[verifier::prophetic]
    spec fn same_data(self, before: Machine<'a>) -> bool {
        self.same_but_copies(before) && self.copies_as(before, before.copies@.len() as int)
    }

    /// Whether the first n copies are the same.
    spec fn copies_as(self, before: Machine<'a>, n: int) -> bool {
        &&& n <= before.copies@.len()
        &&& n <= self.copies@.len()
        &&& forall|i: int| 0 <= i < n ==> #[trigger] self.copies@[i] == before.copies@[i]
    }

    /// Whether only the stack, and what it copies, may have changed.
    #[verifier::prophetic]
    spec fn same_but_copies(self, before: Machine<'a>) -> bool {
        &&& self.end() == before.end()
        &&& self.at_store() == before.at_store()
        &&& self.defs@ == before.defs@
        &&& self.vars == before.vars
        &&& self.memo == before.memo
        &&& self.bindings@ == before.bindings@
        &&& self.thunks@ == before.thunks@
        &&& self.known@.thunks == before.known@.thunks
        &&& self.known@.goal == before.known@.goal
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
            before.stack_ok(), self.same_but_copies(before),
            self.copies_as(before, before.copies_from(k)),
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
            before.copies_from_grows(j, k);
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
            self.same_but_copies(before), self.copies_from(k) == before.copies_from(k),
            0 <= before.copies_from(k), self.copies_as(before, before.copies_from(k) + n),
        ensures self.copied(k, n) == before.copied(k, n),
        decreases n,
    {
        if n > 0 {
            self.same_copied(before, k, n - 1);
            let i = before.copies_from(k) + n - 1;
            assert(self.copies@[i] == before.copies@[i]);
        }
    }

    proof fn same_data_ok(self, before: Machine<'a>)
        requires before.data_ok(), self.same_but_copies(before),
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
            mark(frame) matches Some((b, t)) ==> before.may_drop(b as int, t as int),
        ensures self.ok(), self.wanted() == w, self.fs() == before.fs(),
    {
        let last = before.stack@.len() as int;
        self.same_frames(before, last);
        self.same_data_ok(before);
        assert(self.stack@[last] == frame && self.known@.waiting[last] == w);
        assert forall|j: int| 0 <= j < last implies #[trigger] self.stack@[j] == before.stack@[j] by {}
        if let Some((b, t)) = mark(frame) {
            assert forall|j: int| 0 <= j < last implies
                self.frame_in(#[trigger] self.stack@[j], b as int, t as int) by {
                assert(before.frame_in(before.stack@[j], b as int, t as int));
            }
        }
        assert(self.frame_ok(last));
    }

    /// Returns an argument's normal form, evaluating it first if need be.
    fn force(&mut self, arg: Arg) -> (control: Control)
        requires
            old(self).ok(),
            old(self).argument_ok(arg, old(self).thunks@.len() as int),
            reaches(old(self).fs(), old(self).wanted(), old(self).argument(arg)),
        ensures final(self).ok(), final(self).goes_on(control), final(self).later(*old(self)),
    {
        proof { self.store.grew_nothing(); }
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
            final(self).same_but_copies(*old(self)),
            // Only the last frame may be another, which copies bits.
            forall|j: int| 0 <= j < final(self).stack@.len() ==> #[trigger] final(self).stack@[j] is Copy
                || (j < old(self).stack@.len() && final(self).stack@[j] == old(self).stack@[j]),
    {
        let ghost (before, w) = (*self, self.known@.then);
        let count = self.stack.len();
        let mut n = 0;
        if count > 0 {
            if let Frame::Copy(m) = self.stack[count - 1] {
                n = m;
            }
        }
        if n > 0 {
            // Often the last ones are only a few bits. Those of both may fit together.
            let end = self.copies.len();
            proof {
                assert(before.frame_ok(count - 1));
                before.copies_from_grows(0, count - 1);
                assert(end == before.copies_from(count - 1) + n);
            }
            if let Some(both) = self.store.both_leading(self.copies[end - 1], t) {
                let ghost s = self.copies@[end - 1];
                self.copies[end - 1] = both;
                proof {
                    self.known@.waiting = self.known@.waiting.drop_last().push(w);
                    self.copied_together(before, s, t, w, n as int);
                }
                return;
            }
        }
        self.copies.push(t);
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
            before.copies_from_grows(last, before.stack@.len() as int);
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

    /// Joining the last piece that a frame copies with one more is as good as adding that.
    proof fn copied_together(self, before: Machine<'a>, s: Id, t: Id, w: Term, n: int)
        requires
            before.ok(), before.at_store().has(t), self.same_but_copies(before), n > 0,
            before.stack@.len() > 0, before.stack@.last() matches Frame::Copy(m) && m == n,
            reaches(before.fs(), before.wanted(),
                with_bits(leading_bits(before.at_store().at(t)), w)),
            before.copies@.len() > 0, s == before.copies@.last(),
            self.copies@.len() == before.copies@.len(),
            forall|i: int| 0 <= i < before.copies@.len() - 1
                ==> #[trigger] self.copies@[i] == before.copies@[i],
            self.at_store().has(self.copies@.last()),
            leading_bits(self.at_store().at(self.copies@.last()))
                == leading_bits(before.at_store().at(s)) + leading_bits(before.at_store().at(t)),
            self.stack@ == before.stack@,
            self.known@.waiting == before.known@.waiting.drop_last().push(w),
        ensures self.ok(), self.wanted() == w,
    {
        let last = self.stack@.len() - 1;
        let end = before.copies@.len() - 1;
        let lead = leading_bits(before.at_store().at(t));
        assert(before.frame_ok(last));
        before.copies_from_grows(0, last);
        before.copies_from_grows(last, last + 1);
        assert(before.copies_from(last + 1) == before.copies_from(last) + n);
        self.same_frames(before, last);
        self.same_data_ok(before);
        self.same_copied(before, last, n - 1);
        let bits = before.copied(last, n);
        assert(self.copied(last, n) =~= bits + lead);
        crate::store::bits_twice(bits, lead, w);
        reaches_after_bits(self.fs(), bits, before.known@.waiting[last], with_bits(lead, w));
        reaches_further(self.fs(), self.wanted_by(last),
            with_bits(bits, before.known@.waiting[last]), with_bits(bits + lead, w));
        assert(self.frame_ok(last));
        assert(self.copies_from(last + 1) == self.copies@.len());
        assert forall|i: int| 0 <= i < self.copies@.len()
            implies self.at_store().has(#[trigger] self.copies@[i]) by {
            if i < end { assert(before.at_store().has(before.copies@[i])); }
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
        ensures final(self).ok(), final(self).goes_on(control), final(self).later(*old(self)),
    {
        proof { self.store.grew_nothing(); }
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

/// What a frame drops, if it does: all but the first bindings and thunks.
spec fn mark(frame: Frame) -> Option<(usize, usize)> {
    match frame {
        Frame::Leave { bindings, thunks, .. } => Some((bindings, thunks)),
        Frame::Needed(_, _, bindings, thunks) => Some((bindings, thunks)),
        _ => None,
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

/// How to take the next step of a call.
#[derive(Clone, Copy)]
#[verifier::external_derive]
enum Step {
    /// As usual.
    Unfold,
    /// Go on with this code, where v0 and v1 are these.
    Leap(Id, Id, Arg),
    /// The value has the leading bits of the first term, and then that of the
    /// same function of these.
    Again(Id, Id, Arg),
    /// There may be a leap, given the second argument's value.
    Need,
}

/// A term without variables and functions is a string.
proof fn is_its_bits(t: Term)
    requires no_variables(t), valid_term(t, 0),
    ensures t == with_bits(leading_bits(t), Term::E),
    decreases t,
{
    if let Term::Bit(b, rest) = t {
        is_its_bits(*rest);
        assert(leading_bits(t).drop_first() =~= leading_bits(*rest));
    }
}

/// The most leaps to be making at once, and the most work to do for one.
const MOST_MAKING: u32 = 8;
const MOST_WORK: u32 = 1 << 14;

impl<'a> Machine<'a> {
    // ------------------------------------------- When things come and go

    /// What is on the stack still means the same when there is more.
    proof fn still_all(self, before: Machine<'a>)
        requires before.ok(), self.extends(before), self.data_ok(),
        ensures self.ok(), self.wanted() == before.wanted(), self.fs() == before.fs(),
    {
        same_functions(*before.store, *self.store, self.defs@);
        assert forall|i: int| 0 <= i < self.copies@.len()
            implies self.at_store().has(#[trigger] self.copies@[i]) by {
            self.store.still(*before.store, self.copies@[i]);
        }
        self.still_frames(before, self.stack@.len() as int);
    }

    proof fn still_closed(self, before: Machine<'a>, b: int, t: int)
        requires
            self.extends(before), before.closed_at(b, t),
            b <= before.bindings@.len(), t <= before.thunks@.len(),
        ensures self.closed_at(b, t),
    {
        assert forall|e: int| 0 <= e < b implies self.argument_in(#[trigger] self.bindings@[e].v1, t) by {
            assert(self.bindings@.take(before.bindings@.len() as int)[e] == self.bindings@[e]);
            assert(before.argument_in(before.bindings@[e].v1, t));
        }
        assert forall|i: int| 0 <= i < t implies thunk_in(#[trigger] self.thunks@[i], b) by {
            assert(self.thunks@.take(before.thunks@.len() as int)[i] == self.thunks@[i]);
            assert(thunk_in(before.thunks@[i], b));
        }
    }

    proof fn still_first_in(self, before: Machine<'a>, k: int, b: int, t: int)
        requires
            self.extends(before), before.first_in(k, b, t), k <= before.stack@.len(),
            b <= before.bindings@.len(), t <= before.thunks@.len(),
        ensures self.first_in(k, b, t),
    {
        assert forall|j: int| 0 <= j < k implies self.frame_in(#[trigger] self.stack@[j], b, t) by {
            assert(before.frame_in(before.stack@[j], b, t));
            if let Some((c, u)) = mark(before.stack@[j]) { self.still_closed(before, c as int, u as int); }
        }
    }

    proof fn still_may_drop(self, before: Machine<'a>, b: int, t: int)
        requires self.extends(before), before.may_drop(b, t),
        ensures self.may_drop(b, t),
    {
        self.still_closed(before, b, t);
        self.still_first_in(before, before.stack@.len() as int, b, t);
    }

    proof fn still_copied(self, before: Machine<'a>, k: int, n: int)
        requires
            self.extends(before), before.stack_ok(), self.copies_from(k) == before.copies_from(k),
            0 <= before.copies_from(k), before.copies_from(k) + n <= before.copies@.len(),
        ensures self.copied(k, n) == before.copied(k, n),
        decreases n,
    {
        if n > 0 {
            self.still_copied(before, k, n - 1);
            self.store.still(*before.store, before.copies@[before.copies_from(k) + n - 1]);
        }
    }

    proof fn still_frames(self, before: Machine<'a>, k: int)
        requires
            before.ok(), self.extends(before), self.fs() == before.fs(),
            0 <= k <= before.stack@.len(),
        ensures
            self.copies_from(k) == before.copies_from(k),
            forall|j: int| 0 <= j < k ==> #[trigger] self.frame_ok(j),
        decreases k,
    {
        if k > 0 {
            let j = k - 1;
            self.still_frames(before, j);
            assert(before.frame_ok(j));
            let (n, t) = (before.bindings@.len() as int, before.thunks@.len() as int);
            match before.stack@[j] {
                Frame::Copy(n) => {
                    before.copies_from_grows(k, before.stack@.len() as int);
                    before.copies_from_grows(0, j);
                    self.still_copied(before, j, n as int);
                }
                Frame::Apply(_, b, env) => self.same_meaning(before, b, env),
                Frame::Stuck(_, a) | Frame::Needed(_, a, _, _) => self.store.still(*before.store, a),
                Frame::Fill(i) => {
                    assert(self.known@.thunks.take(t)[i as int] == self.known@.thunks[i as int]);
                }
                Frame::RememberTerm(a) => self.store.still(*before.store, a),
                Frame::Leave { call, .. } => if let Some(call) = call {
                    self.store.still(*before.store, call.a);
                    self.store.still(*before.store, call.b);
                },
            }
            if let Some((b, u)) = mark(before.stack@[j]) {
                self.still_closed(before, b as int, u as int);
                self.still_first_in(before, j, b as int, u as int);
            }
        }
    }

    /// Without the last frame, what it gave is wanted.
    proof fn popped(self, before: Machine<'a>)
        requires
            before.ok(), before.stack@.len() > 0, self.same_data(before),
            self.copies@ == before.copies@,
            self.stack@ == before.stack@.drop_last(),
            self.known@.waiting == before.known@.waiting.drop_last(),
        ensures
            self.data_ok(), self.fs() == before.fs(),
            self.wanted() == before.wanted_by(before.stack@.len() - 1),
            before.frame_ok(before.stack@.len() - 1),
            forall|k: int| 0 <= k < self.stack@.len() ==> #[trigger] self.frame_ok(k),
            self.copies_from(self.stack@.len() as int) == before.copies_from(before.stack@.len() - 1),
            !(before.stack@.last() is Copy) ==> self.ok(),
    {
        let last = before.stack@.len() - 1;
        assert(before.frame_ok(last));
        self.same_data_ok(before);
        self.same_frames(before, last);
        assert(before.copies_from(last + 1) == before.copies@.len());
    }

    /// Only the first bindings and thunks are left, and nothing needs the others.
    #[verifier::prophetic]
    spec fn dropped(self, before: Machine<'a>, b: int, t: int) -> bool {
        &&& self.end() == before.end()
        &&& self.at_store() == before.at_store()
        &&& self.defs@ == before.defs@
        &&& self.vars == before.vars
        &&& self.memo == before.memo
        &&& self.stack@ == before.stack@
        &&& self.copies@ == before.copies@
        &&& self.known@.waiting == before.known@.waiting
        &&& self.known@.goal == before.known@.goal
        &&& self.bindings@ == before.bindings@.take(b)
        &&& self.thunks@ == before.thunks@.take(t)
        &&& self.known@.thunks == before.known@.thunks.take(t)
    }

    proof fn dropped_ok(self, before: Machine<'a>, b: int, t: int)
        requires before.ok(), 0 <= b, 0 <= t, before.may_drop(b, t), self.dropped(before, b, t),
        ensures self.ok(), self.wanted() == before.wanted(), self.fs() == before.fs(),
    {
        assert forall|e: int| 0 <= e < b implies #[trigger] self.bindings_ok(e) by {
            assert(before.bindings_ok(e));
            assert(before.argument_in(before.bindings@[e].v1, t));
        }
        assert forall|i: int| 0 <= i < t implies #[trigger] self.thunk_ok(i) by {
            assert(before.thunk_ok(i));
            assert(thunk_in(before.thunks@[i], b));
            if let Thunk::Pending(_, Some(e)) = before.thunks@[i] {
                assert(before.argument_in(before.bindings@[e as int].v1, t));
            }
        }
        self.dropped_frames(before, b, t, self.stack@.len() as int);
    }

    proof fn dropped_frames(self, before: Machine<'a>, b: int, t: int, k: int)
        requires
            before.ok(), 0 <= b, 0 <= t, before.may_drop(b, t), self.dropped(before, b, t),
            0 <= k <= before.stack@.len(),
        ensures
            self.copies_from(k) == before.copies_from(k),
            forall|j: int| 0 <= j < k ==> #[trigger] self.frame_ok(j),
        decreases k,
    {
        if k > 0 {
            let j = k - 1;
            self.dropped_frames(before, b, t, j);
            assert(before.frame_ok(j));
            assert(before.frame_in(before.stack@[j], b, t));
            if let Frame::Apply(_, _, Some(e)) = before.stack@[j] {
                assert(before.argument_in(before.bindings@[e as int].v1, t));
            }
            if let Frame::Copy(n) = before.stack@[j] { self.dropped_copied(before, j, n as int); }
            if let Some((c, u)) = mark(before.stack@[j]) {
                assert forall|i: int| 0 <= i < j implies
                    self.frame_in(#[trigger] self.stack@[i], c as int, u as int) by {
                    assert(before.frame_in(before.stack@[i], c as int, u as int));
                    if let Some((d, v)) = mark(before.stack@[i]) { self.dropped_closed(before, b, t, d as int, v as int); }
                }
                self.dropped_closed(before, b, t, c as int, u as int);
            }
        }
    }

    proof fn dropped_closed(self, before: Machine<'a>, b: int, t: int, c: int, u: int)
        requires
            self.dropped(before, b, t), 0 <= c <= b, 0 <= u <= t,
            b <= before.bindings@.len(), t <= before.thunks@.len(), before.closed_at(c, u),
        ensures self.closed_at(c, u),
    {
        assert forall|e: int| 0 <= e < c implies self.argument_in(#[trigger] self.bindings@[e].v1, u) by {
            assert(before.argument_in(before.bindings@[e].v1, u));
        }
        assert forall|i: int| 0 <= i < u implies thunk_in(#[trigger] self.thunks@[i], c) by {
            assert(thunk_in(before.thunks@[i], c));
        }
    }

    proof fn dropped_copied(self, before: Machine<'a>, k: int, n: int)
        requires self.dropped_like(before), self.copies_from(k) == before.copies_from(k),
        ensures self.copied(k, n) == before.copied(k, n),
        decreases n,
    {
        if n > 0 { self.dropped_copied(before, k, n - 1); }
    }

    spec fn dropped_like(self, before: Machine<'a>) -> bool {
        self.at_store() == before.at_store() && self.copies@ == before.copies@
    }

    // ------------------------------------------------------------- Frames

    /// Like `leave`, and remembers the value as that of `call`, if there is one.
    /// What is wanted from then on is what `then` says.
    fn remember(&mut self, call: Option<Call>, thunks: usize)
        requires
            old(self).ok(), old(self).may_drop(old(self).bindings@.len() as int, thunks as int),
            reaches(old(self).fs(), old(self).wanted(), old(self).known@.then),
            call matches Some(call) ==> old(self).at_store().has(call.a)
                && old(self).at_store().has(call.b)
                && reaches(old(self).fs(), call_term(old(self).at_store(), call), old(self).known@.then),
        ensures
            final(self).ok(), final(self).same_data(*old(self)),
            final(self).copies@ == old(self).copies@,
            final(self).wanted() == old(self).known@.then,
            final(self).known@.then == old(self).known@.then,
    {
        // If this value is about to become another body's, that one's `Leave`
        // drops all that this one would. Then a function that puts bits in front
        // of its recursive call's value takes no more stack for each.
        let count = self.stack.len();
        let mut leaving = false;
        if call.is_none() && count > 0 {
            leaving = match self.stack[count - 1] {
                Frame::Leave { .. } => true,
                Frame::Copy(_) => if count > 1 {
                    match self.stack[count - 2] { Frame::Leave { .. } => true, _ => false }
                } else {
                    false
                },
                _ => false,
            };
        }
        let ghost before = *self;
        proof { assert(self.copies@.take(self.copies@.len() as int) =~= self.copies@); }
        if leaving {
            proof {
                let (last, w) = (count - 1, self.known@.then);
                assert(before.frame_ok(last as int));
                self.known@.waiting = self.known@.waiting.drop_last().push(w);
                self.same_data_ok(before);
                self.same_frames(before, last as int);
                let old_w = before.known@.waiting[last as int];
                match before.stack@[last as int] {
                    Frame::Copy(n) => {
                        before.copies_from_grows(0, last as int);
                        before.copies_from_grows(last as int, count as int);
                        self.same_copied(before, last as int, n as int);
                        let bits = before.copied(last as int, n as int);
                        reaches_after_bits(self.fs(), bits, old_w, w);
                        reaches_further(self.fs(), self.wanted_by(last as int),
                            with_bits(bits, old_w), with_bits(bits, w));
                    }
                    Frame::Leave { call, .. } => {
                        reaches_further(self.fs(), self.wanted_by(last as int), old_w, w);
                        if let Some(call) = call {
                            reaches_further(self.fs(), call_term(self.at_store(), call), old_w, w);
                        }
                    }
                    _ => {}
                }
                if let Some((b, t)) = mark(before.stack@[last as int]) {
                    assert forall|j: int| 0 <= j < last implies
                        self.frame_in(#[trigger] self.stack@[j], b as int, t as int) by {
                        assert(before.frame_in(before.stack@[j], b as int, t as int));
                    }
                }
                assert(self.frame_ok(last as int));
                assert(self.copies_from(count as int) == before.copies_from(count as int));
            }
        } else {
            let bindings = self.bindings.len();
            let frame = Frame::Leave { bindings, thunks, call };
            self.stack.push(frame);
            proof {
                self.known@.waiting = self.known@.waiting.push(self.known@.then);
                self.push_ok(before, frame, self.known@.then);
            }
        }
    }

    /// Drops all but the first bindings and thunks.
    fn drop_to(&mut self, bindings: usize, thunks: usize)
        requires old(self).ok(), old(self).may_drop(bindings as int, thunks as int),
        ensures
            final(self).ok(), final(self).wanted() == old(self).wanted(),
            final(self).at_store() == old(self).at_store(), final(self).defs@ == old(self).defs@,
            final(self).bindings@.len() == bindings, final(self).thunks@.len() == thunks,
            final(self).stack@ == old(self).stack@, final(self).known@.goal == old(self).known@.goal,
            final(self).end() == old(self).end(),
    {
        self.bindings.truncate(bindings);
        self.thunks.truncate(thunks);
        proof {
            self.known@.thunks = self.known@.thunks.take(thunks as int);
            self.dropped_ok(*old(self), bindings as int, thunks as int);
        }
    }

    /// Goes on by one step, unless it's done. Then this gives the value.
    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    fn step(&mut self, control: &mut Control) -> (done: Option<Id>)
        requires old(self).ok(), old(self).goes_on(*old(control)),
        ensures
            final(self).ok(), final(self).later(*old(self)),
            match done {
                None => final(self).goes_on(*final(control)),
                Some(v) => value_of(final(self).at_store(), final(self).fs(), old(self).known@.goal, v),
            },
    {
        #[cfg(test)]
        {
            self.memo.leaps.steps += 1;
        }
        proof { self.store.grew_nothing(); }
        *control = match *control {
            Eval(t, env) => self.eval(t, env),
            Return(v) => {
                if self.stack.len() == 0 {
                    return Some(v);
                }
                self.resume(v)
            }
        };
        None
    }

    /// Whether this is the same machine, further on.
    #[verifier::prophetic]
    spec fn later(self, before: Machine<'a>) -> bool {
        &&& self.end() == before.end()
        &&& self.at_store().grew(before.at_store())
        &&& self.defs@ == before.defs@
        &&& self.known@.goal == before.known@.goal
    }

    proof fn later_twice(self, middle: Machine<'a>, before: Machine<'a>)
        requires self.later(middle), middle.later(before),
        ensures self.later(before),
    {
        self.at_store().grew_twice(middle.at_store(), before.at_store());
    }

    /// Hands a value to the last frame.
    #[verifier::exec_allows_no_decreases_clause]
    fn resume(&mut self, v: Id) -> (control: Control)
        requires old(self).ok(), old(self).stack@.len() > 0, old(self).goes_on(Return(v)),
        ensures final(self).ok(), final(self).goes_on(control), final(self).later(*old(self)),
    {
        let count = self.stack.len();
        if let Frame::Copy(n) = self.stack[count - 1] {
            return Return(self.uncopy(n, v));
        }
        let frame = self.stack.pop().unwrap();
        let ghost before = *old(self);
        let ghost (last, w) = (before.stack@.len() - 1, before.wanted());
        proof {
            self.known@.waiting = self.known@.waiting.drop_last();
            assert(self.copies@.take(before.copies@.len() as int) =~= before.copies@);
            self.popped(before);
            self.store.grew_nothing();
        }
        let ghost there = *self;
        match frame {
            // This was dealt with above.
            Frame::Copy(_) => Return(v),
            Frame::Apply(f, b, env) => {
                if self.gives_second(f, v) {
                    // Then go on with that, instead of putting it off and coming back to it.
                    proof {
                        let t = there.meaning(b, env);
                        reaches_itself(self.fs(), t);
                        reaches_in_call(self.fs(), f, w, t, self.at_store().at(v), t);
                        let call = Term::Call(f, Box::new(self.at_store().at(v)), Box::new(t));
                        reaches_further(self.fs(), self.wanted(), before.given(last, w), call);
                        reaches_further(self.fs(), self.wanted(), call, t);
                    }
                    return Eval(b, env);
                }
                let thunks = self.thunks.len();
                proof { self.may_drop_nothing(); }
                let b_ = self.suspend(b, env);
                proof {
                    let t = self.meaning(b, env);
                    self.still_may_drop(there, there.bindings@.len() as int, thunks as int);
                    self.store.still(*there.store, v);
                    reaches_in_call(self.fs(), f, w, there.meaning(b, env), self.at_store().at(v), self.argument(b_));
                    reaches_further(self.fs(), self.wanted(), before.given(last, w),
                        Term::Call(f, Box::new(self.at_store().at(v)), Box::new(self.argument(b_))));
                }
                let ghost middle = *self;
                let control = self.apply(f, v, b_, thunks);
                proof { self.later_twice(middle, before); }
                control
            }
            Frame::Stuck(f, a) => {
                let r = self.store.call(f, a, v);
                proof {
                    self.memo.still(*there.store, *self.store, there.fs());
                    assert(self.thunks@.take(there.thunks@.len() as int) =~= there.thunks@);
                    assert(self.bindings@.take(there.bindings@.len() as int) =~= there.bindings@);
                    assert(self.known@.thunks.take(there.thunks@.len() as int) =~= there.known@.thunks);
                    self.still_ok(there);
                    self.still_all(there);
                    let (x, y) = (there.at_store().at(a), there.at_store().at(v));
                    reaches_itself(self.fs(), x);
                    reaches_in_call(self.fs(), f, x, w, x, y);
                    reaches_further(self.fs(), self.wanted(), before.given(last, w),
                        Term::Call(f, Box::new(x), Box::new(y)));
                }
                Return(r)
            }
            Frame::Fill(i) => {
                self.thunks[i] = Thunk::Done(v);
                proof {
                    reaches_further(self.fs(), self.wanted(), w, self.at_store().at(v));
                    self.filled_ok(there, i as int, v);
                }
                Return(v)
            }
            Frame::Leave { bindings, thunks, call } => {
                proof {
                    assert forall|j: int| 0 <= j < last implies
                        self.frame_in(#[trigger] self.stack@[j], bindings as int, thunks as int) by {
                        assert(before.frame_in(before.stack@[j], bindings as int, thunks as int));
                    }
                    reaches_further(self.fs(), self.wanted(), w, self.at_store().at(v));
                }
                self.drop_to(bindings, thunks);
                if let Some(call) = call {
                    let ghost there = *self;
                    let fns = self.store.fns(v);
                    if fns <= self.defs.len() as u64 {
                        proof {
                            let t = self.at_store().at(v);
                            crate::soundness::more_functions(t, fns as nat, self.fs().len());
                            reaches_further(self.fs(), call_term(self.at_store(), call), w, t);
                            assert(call_known(self.at_store(), self.fs(), call, v));
                        }
                        self.memo.calls.insert(call, v);
                        proof { self.memo_changed(there); }
                    }
                }
                Return(v)
            }
            Frame::Needed(f, a, bindings, thunks) => {
                proof {
                    assert forall|j: int| 0 <= j < last implies
                        self.frame_in(#[trigger] self.stack@[j], bindings as int, thunks as int) by {
                        assert(before.frame_in(before.stack@[j], bindings as int, thunks as int));
                    }
                    let (x, y) = (self.at_store().at(a), self.at_store().at(v));
                    reaches_itself(self.fs(), x);
                    reaches_in_call(self.fs(), f, x, w, x, y);
                    reaches_further(self.fs(), self.wanted(), before.given(last, w),
                        Term::Call(f, Box::new(x), Box::new(y)));
                }
                self.drop_to(bindings, thunks);
                proof { self.may_drop_nothing(); }
                let ghost middle = *self;
                let control = self.apply(f, a, Arg::Value(v), thunks);
                proof { self.later_twice(middle, before); }
                control
            }
            Frame::RememberTerm(t) => {
                proof {
                    reaches_further(self.fs(), self.wanted(), w, self.at_store().at(v));
                }
                let fns = self.store.fns(v);
                if fns <= self.defs.len() as u64 {
                    proof {
                        let u = self.at_store().at(v);
                        crate::soundness::more_functions(u, fns as nat, self.fs().len());
                        assert(term_known(self.at_store(), self.fs(), t, v));
                    }
                    self.memo.terms.insert(t, v);
                    proof { self.memo_changed(there); }
                }
                Return(v)
            }
        }
    }
}

impl<'a> Machine<'a> {
    /// Nothing changed but what is remembered.
    proof fn memo_changed(self, before: Machine<'a>)
        requires
            before.ok(), self.memo.ok(self.at_store(), before.fs()),
            self.at_store() == before.at_store(), self.defs@ == before.defs@, self.vars == before.vars,
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.stack@ == before.stack@, self.copies@ == before.copies@,
            self.known@ == before.known@, self.end() == before.end(),
        ensures self.ok(), self.wanted() == before.wanted(), self.fs() == before.fs(), self.extends(before),
    {
        self.store.grew_nothing();
        self.extends_all(before);
        self.still_ok(before);
        self.still_all(before);
    }

    proof fn extends_all(self, before: Machine<'a>)
        requires
            before.data_ok(), self.store.grew(*before.store), self.defs@ == before.defs@,
            self.vars == before.vars, self.end() == before.end(),
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.stack@ == before.stack@, self.copies@ == before.copies@,
            self.known@ == before.known@,
        ensures self.extends(before),
    {
        assert(self.thunks@.take(before.thunks@.len() as int) =~= before.thunks@);
        assert(self.bindings@.take(before.bindings@.len() as int) =~= before.bindings@);
        assert(self.known@.thunks.take(before.thunks@.len() as int) =~= before.known@.thunks);
    }

    /// Only the store grew.
    proof fn store_grew(self, before: Machine<'a>)
        requires
            before.ok(), self.store.ok(), self.store.grew(*before.store), self.memo == before.memo,
            self.defs@ == before.defs@, self.vars == before.vars, self.end() == before.end(),
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.stack@ == before.stack@, self.copies@ == before.copies@,
            self.known@ == before.known@,
        ensures self.ok(), self.wanted() == before.wanted(), self.fs() == before.fs(), self.extends(before),
    {
        same_functions(*before.store, *self.store, self.defs@);
        self.memo.still(*before.store, *self.store, before.fs());
        self.extends_all(before);
        self.still_ok(before);
        self.still_all(before);
    }

    /// A thunk was evaluated.
    proof fn filled_ok(self, before: Machine<'a>, i: int, v: Id)
        requires
            before.ok(), 0 <= i < before.thunks@.len(),
            value_of(before.at_store(), before.fs(), before.known@.thunks[i], v),
            self.at_store() == before.at_store(), self.defs@ == before.defs@, self.memo == before.memo,
            self.vars == before.vars, self.end() == before.end(),
            self.bindings@ == before.bindings@, self.stack@ == before.stack@,
            self.copies@ == before.copies@, self.known@ == before.known@,
            self.thunks@ == before.thunks@.update(i, Thunk::Done(v)),
        ensures self.ok(), self.wanted() == before.wanted(), self.fs() == before.fs(),
    {
        assert forall|e: int| 0 <= e < self.bindings@.len() implies #[trigger] self.bindings_ok(e) by {
            assert(before.bindings_ok(e));
        }
        assert forall|j: int| 0 <= j < self.thunks@.len() implies #[trigger] self.thunk_ok(j) by {
            assert(before.thunk_ok(j));
        }
        self.filled_frames(before, i, v, self.stack@.len() as int);
    }

    proof fn filled_frames(self, before: Machine<'a>, i: int, v: Id, k: int)
        requires
            before.ok(), 0 <= i < before.thunks@.len(), 0 <= k <= before.stack@.len(),
            self.at_store() == before.at_store(), self.defs@ == before.defs@,
            self.bindings@ == before.bindings@, self.stack@ == before.stack@,
            self.copies@ == before.copies@, self.known@ == before.known@,
            self.thunks@ == before.thunks@.update(i, Thunk::Done(v)),
        ensures
            self.copies_from(k) == before.copies_from(k),
            forall|j: int| 0 <= j < k ==> #[trigger] self.frame_ok(j),
        decreases k,
    {
        if k > 0 {
            let j = k - 1;
            self.filled_frames(before, i, v, j);
            assert(before.frame_ok(j));
            if let Frame::Copy(n) = before.stack@[j] { self.dropped_copied(before, j, n as int); }
            assert forall|b: int, t: int| #[trigger] before.closed_at(b, t) && t <= before.thunks@.len()
                implies self.closed_at(b, t) by {
                assert forall|m: int| 0 <= m < t implies thunk_in(#[trigger] self.thunks@[m], b) by {
                    assert(thunk_in(before.thunks@[m], b));
                }
                assert forall|e: int| 0 <= e < b implies
                    self.argument_in(#[trigger] self.bindings@[e].v1, t) by {
                    assert(before.argument_in(before.bindings@[e].v1, t));
                }
            }
            if let Some((b, t)) = mark(before.stack@[j]) {
                assert forall|m: int| 0 <= m < j implies
                    self.frame_in(#[trigger] self.stack@[m], b as int, t as int) by {
                    assert(before.frame_in(before.stack@[m], b as int, t as int));
                    if let Some((c, u)) = mark(before.stack@[m]) {
                        assert(before.closed_at(c as int, u as int));
                    }
                }
                assert(before.closed_at(b as int, t as int));
            }
        }
    }

    /// The leading bits of the last frame's terms, but for the first i.
    spec fn copied_after(self, k: int, i: int, n: int) -> Bits
        decreases n - i,
    {
        if i >= n {
            seq![]
        } else {
            leading_bits(self.at_store().at(self.copies@[self.copies_from(k) + i]))
                + self.copied_after(k, i + 1, n)
        }
    }

    proof fn copied_in_two(self, k: int, i: int, n: int)
        requires 0 <= i <= n,
        ensures self.copied(k, n) == self.copied(k, i) + self.copied_after(k, i, n),
        decreases n - i,
    {
        if i < n {
            self.copied_in_two(k, i + 1, n);
            assert(self.copied(k, n) =~= self.copied(k, i) + self.copied_after(k, i, n));
        } else {
            assert(self.copied(k, n) =~= self.copied(k, i) + self.copied_after(k, i, n));
        }
    }

    proof fn still_copied_after(self, before: Machine<'a>, k: int, i: int, n: int)
        requires
            self.extends(before), before.stack_ok(), self.copies_from(k) == before.copies_from(k),
            0 <= before.copies_from(k), 0 <= i, before.copies_from(k) + n <= before.copies@.len(),
        ensures self.copied_after(k, i, n) == before.copied_after(k, i, n),
        decreases n - i,
    {
        if i < n {
            self.still_copied_after(before, k, i + 1, n);
            self.store.still(*before.store, before.copies@[before.copies_from(k) + i]);
        }
    }

    /// Hands a value to the last frame, which puts the bits of n terms in front.
    fn uncopy(&mut self, n: usize, v: Id) -> (r: Id)
        requires
            old(self).ok(), old(self).stack@.len() > 0, old(self).stack@.last() == Frame::Copy(n),
            old(self).goes_on(Return(v)),
        ensures final(self).ok(), final(self).goes_on(Return(r)), final(self).later(*old(self)),
    {
        let ghost (first, last, w) = (*self, self.stack@.len() - 1, self.wanted());
        let ghost value = self.at_store().at(v);
        proof {
            self.copies_from_grows(0, last);
            assert(self.copies_from(last + 1) == self.copies_from(last) + n);
            self.store.grew_nothing();
            self.extends_all(first);
        }
        let start = self.copies.len() - n;
        let (mut r, mut i) = (v, n);
        while i > 0
            invariant
                self.ok(), self.extends(first), first == *old(self), first.ok(), i <= n,
                last == first.stack@.len() - 1, last >= 0, first.stack@.last() == Frame::Copy(n),
                self.fs() == first.fs(), self.known@ == first.known@, self.wanted() == w,
                start == self.copies_from(last), start + n == self.copies@.len(),
                self.at_store().has(r), settled(self.fs(), value),
                self.at_store().at(r) == with_bits(self.copied_after(last, i as int, n as int), value),
            decreases i,
        {
            i -= 1;
            let ghost there = *self;
            let t = self.copies[self.copies.len() - (n - i)];
            proof { assert(self.at_store().has(self.copies@[start + i])); }
            let new = self.store.copy_bits(t, r);
            proof {
                let (bits, head) = choose|bits: Bits, head: Term| !(head is Bit)
                    && there.at_store().at(t) == #[trigger] with_bits(bits, head)
                    && self.at_store().at(new) == with_bits(bits, there.at_store().at(r));
                leading_bits_are(bits, head);
                crate::store::bits_twice(bits, there.copied_after(last, i + 1, n as int), value);
                self.store_grew(there);
                self.store.grew_twice(*there.store, *first.store);
                self.extends_all(first);
                self.still_copied_after(there, last, i as int, n as int);
            }
            r = new;
        }
        let ghost there = *self;
        self.stack.pop();
        self.copies.truncate(start);
        proof {
            self.known@.waiting = self.known@.waiting.drop_last();
            let bits = there.copied(last, n as int);
            there.copied_in_two(last, 0, n as int);
            assert(there.copied(last, 0) + there.copied_after(last, 0, n as int)
                =~= there.copied_after(last, 0, n as int));
            assert(there.frame_ok(last));
            self.uncopied(there);
            reaches_after_bits(self.fs(), bits, w, value);
            reaches_further(self.fs(), self.wanted(), with_bits(bits, w), with_bits(bits, value));
            settled_after_bits(self.fs(), bits, value);
        }
        r
    }

    /// The last frame, which copied bits, is gone with its terms.
    proof fn uncopied(self, before: Machine<'a>)
        requires
            before.ok(), before.stack@.len() > 0, before.stack@.last() is Copy,
            self.at_store() == before.at_store(), self.defs@ == before.defs@, self.memo == before.memo,
            self.vars == before.vars, self.end() == before.end(),
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.known@.thunks == before.known@.thunks, self.known@.goal == before.known@.goal,
            self.stack@ == before.stack@.drop_last(),
            self.known@.waiting == before.known@.waiting.drop_last(),
            self.copies@ == before.copies@.take(before.copies_from(before.stack@.len() - 1)),
        ensures
            self.ok(), self.fs() == before.fs(),
            self.wanted() == before.wanted_by(before.stack@.len() - 1),
    {
        let last = before.stack@.len() - 1;
        before.copies_from_grows(0, last);
        before.copies_from_grows(last, last + 1);
        assert forall|e: int| 0 <= e < self.bindings@.len() implies #[trigger] self.bindings_ok(e) by {
            assert(before.bindings_ok(e));
        }
        assert forall|j: int| 0 <= j < self.thunks@.len() implies #[trigger] self.thunk_ok(j) by {
            assert(before.thunk_ok(j));
        }
        assert forall|i: int| 0 <= i < self.copies@.len()
            implies self.at_store().has(#[trigger] self.copies@[i]) by {
            assert(before.at_store().has(before.copies@[i]));
        }
        self.uncopied_frames(before, last);
    }

    proof fn uncopied_frames(self, before: Machine<'a>, k: int)
        requires
            before.ok(), 0 <= k < before.stack@.len(),
            self.at_store() == before.at_store(), self.defs@ == before.defs@,
            self.bindings@ == before.bindings@, self.thunks@ == before.thunks@,
            self.known@.thunks == before.known@.thunks, self.known@.goal == before.known@.goal,
            self.stack@ == before.stack@.drop_last(),
            self.known@.waiting == before.known@.waiting.drop_last(),
            self.copies@ == before.copies@.take(before.copies_from(before.stack@.len() - 1)),
            0 <= before.copies_from(before.stack@.len() - 1) <= before.copies@.len(),
        ensures
            self.copies_from(k) == before.copies_from(k),
            forall|j: int| 0 <= j < k ==> #[trigger] self.frame_ok(j),
        decreases k,
    {
        if k > 0 {
            let j = k - 1;
            self.uncopied_frames(before, j);
            assert(before.frame_ok(j));
            if let Frame::Copy(n) = before.stack@[j] {
                before.copies_from_grows(0, j);
                before.copies_from_grows(k, before.stack@.len() - 1);
                self.uncopied_copied(before, j, n as int);
            }
            if let Some((b, t)) = mark(before.stack@[j]) {
                assert forall|m: int| 0 <= m < j implies
                    self.frame_in(#[trigger] self.stack@[m], b as int, t as int) by {
                    assert(before.frame_in(before.stack@[m], b as int, t as int));
                }
            }
        }
    }

    proof fn uncopied_copied(self, before: Machine<'a>, k: int, n: int)
        requires
            self.at_store() == before.at_store(), self.copies_from(k) == before.copies_from(k),
            0 <= before.copies_from(k), before.copies_from(k) + n <= self.copies@.len(),
            self.copies@ == before.copies@.take(self.copies@.len() as int),
            self.copies@.len() <= before.copies@.len(),
        ensures self.copied(k, n) == before.copied(k, n),
        decreases n,
    {
        if n > 0 { self.uncopied_copied(before, k, n - 1); }
    }
}

impl<'a> Machine<'a> {
    /// The terms for v0 and v1 that some code stands for its own with.
    spec fn with_arguments(self, code: Id, v0: Id, v1: Arg) -> Term {
        subst(self.at_store().at(code), map![0u32 => self.at_store().at(v0), 1u32 => self.argument(v1)])
    }

    /// The call `fN a b`.
    spec fn call_of(self, f: u32, a: Id, b: Arg) -> Term {
        Term::Call(f, Box::new(self.at_store().at(a)), Box::new(self.argument(b)))
    }

    spec fn normal(self, a: Id) -> bool {
        self.at_store().has(a) && settled(self.fs(), self.at_store().at(a))
    }

    spec fn vars_ok(self) -> bool {
        let s = self.at_store();
        &&& s.has(self.vars[0]) && s.at(self.vars[0]) == Term::Var(0) && self.vars[0].word() == 1
        &&& s.has(self.vars[1]) && s.at(self.vars[1]) == Term::Var(1) && self.vars[1].word() == 1
    }

    /// Whether a step for the call `fN a b` is right.
    spec fn step_ok(self, f: u32, t: Term, step: Step) -> bool {
        let n = self.thunks@.len() as int;
        match step {
            Step::Unfold | Step::Need => true,
            Step::Leap(code, v0, v1) => code_good(self.at_store(), self.fs(), code)
                && self.normal(v0) && self.argument_ok(v1, n)
                && reaches(self.fs(), t, self.with_arguments(code, v0, v1)),
            Step::Again(out, a, b) => self.at_store().has(out) && self.normal(a)
                && self.argument_ok(b, n)
                && reaches(self.fs(), t,
                    with_bits(leading_bits(self.at_store().at(out)), self.call_of(f, a, b))),
        }
    }

    /// The argument `code` in `env`, left unevaluated unless its normal form
    /// is at hand: it is a literal, a variable, bits and then one of those, or
    /// already evaluated.
    #[verifier::exec_allows_no_decreases_clause]
    fn suspend(&mut self, code: Id, env: Env) -> (arg: Arg)
        requires old(self).ok(), old(self).code_ok(code, env),
        ensures
            final(self).ok(), final(self).extends(*old(self)), final(self).memo == old(self).memo,
            final(self).vars == old(self).vars, final(self).fs() == old(self).fs(),
            final(self).bindings@ == old(self).bindings@,
            final(self).wanted() == old(self).wanted(),
            final(self).argument_ok(arg, final(self).thunks@.len() as int),
            reaches(final(self).fs(), old(self).meaning(code, env), final(self).argument(arg)),
    {
        let ghost (before, here) = (*self, self.at_store().at(code));
        proof {
            self.store.grew_nothing();
            self.extends_all(before);
            reaches_itself(self.fs(), self.meaning(code, env));
        }
        if self.store.is_literal(code) {
            proof {
                literal_is_settled(self.fs(), here);
                if let Some(e) = env {
                    let b = self.bindings@[e as int];
                    crate::proof::subst_closed(here,
                        map![0u32 => self.at_store().at(b.v0), 1u32 => self.argument(b.v1)]);
                }
            }
            return Arg::Value(code);
        }
        proof {
            if let Some(e) = env { assert(self.bindings_ok(e as int)); }
        }
        match (self.store.node(code), env) {
            (Node::Var(x), Some(env)) => if x == 0 {
                Arg::Value(self.bindings[env].v0)
            } else {
                match self.bindings[env].v1 {
                    Arg::Lazy(i) => {
                        proof { assert(self.thunk_ok(i as int)); }
                        match self.thunks[i] {
                            Thunk::Done(v) => Arg::Value(v),
                            Thunk::Pending(..) => Arg::Lazy(i),
                        }
                    }
                    value => value,
                }
            },
            (Node::Var(_), None) => Arg::Value(code),
            (Node::Bit(..), Some(_)) => {
                let head = self.store.skip_bits(code);
                if let Node::Var(_) = self.store.node(head) {
                    proof { self.bits_then(code, head, env); }
                    if let Arg::Value(v) = self.suspend(head, env) {
                        let ghost middle = *self;
                        proof { middle.store.still(*before.store, code); }
                        let r = self.store.copy_bits(code, v);
                        proof {
                            let bits = leading_bits(here);
                            let (b, h) = choose|b: Bits, h: Term| !(h is Bit)
                                && middle.at_store().at(code) == #[trigger] with_bits(b, h)
                                && self.at_store().at(r) == with_bits(b, middle.at_store().at(v));
                            leading_bits_are(b, h);
                            self.store_grew(middle);
                            self.extends_twice(middle, before);
                            reaches_after_bits(self.fs(), bits, before.meaning(head, env), middle.at_store().at(v));
                            settled_after_bits(self.fs(), bits, middle.at_store().at(v));
                        }
                        return Arg::Value(r);
                    }
                    let ghost middle = *self;
                    proof { self.same_meaning(before, code, env); }
                    let arg = self.delay(code, env);
                    proof {
                        self.still_all(middle);
                        self.extends_twice(middle, before);
                        reaches_itself(self.fs(), before.meaning(code, env));
                    }
                    return arg;
                }
                let arg = self.delay(code, env);
                proof { self.still_all(before); }
                arg
            }
            _ => {
                let arg = self.delay(code, env);
                proof { self.still_all(before); }
                arg
            }
        }
    }

    proof fn extends_twice(self, middle: Machine<'a>, before: Machine<'a>)
        requires self.extends(middle), middle.extends(before),
        ensures self.extends(before),
    {
        self.store.grew_twice(*middle.store, *before.store);
        let (b, t) = (before.bindings@.len() as int, before.thunks@.len() as int);
        assert(self.bindings@.take(b) =~= middle.bindings@.take(b));
        assert(self.thunks@.take(t) =~= middle.thunks@.take(t));
        assert(self.known@.thunks.take(t) =~= middle.known@.thunks.take(t));
    }
}

impl<'a> Machine<'a> {
    /// Unfolds the call `fN a b`, for a normal term `a`, if `a`'s shape is
    /// known. There were `thunks` thunks before `b` was made.
    #[verifier::exec_allows_no_decreases_clause]
    fn apply(&mut self, f: u32, a: Id, b: Arg, thunks: usize) -> (control: Control)
        requires
            old(self).ok(), f < old(self).defs@.len(), old(self).normal(a),
            old(self).argument_ok(b, old(self).thunks@.len() as int),
            old(self).may_drop(old(self).bindings@.len() as int, thunks as int),
            reaches(old(self).fs(), old(self).wanted(), old(self).call_of(f, a, b)),
        ensures final(self).ok(), final(self).goes_on(control), final(self).later(*old(self)),
    {
        let ghost first_ = *self;
        let (mut a, mut b, mut thunks) = (a, b, thunks);
        let plan = self.memo.leaps.plan_of(f);
        proof { self.store.grew_nothing(); }
        if plan.copies && self.store.is_long(a) && self.gives_second_at_end(f) {
            // A long string followed by nothing is that string. To know that, this needs what
            // follows, which it would need at the end in any case.
            match b {
                Arg::Lazy(_) => {
                    let frame = Frame::Needed(f, a, self.bindings.len(), thunks);
                    self.stack.push(frame);
                    proof {
                        let w = self.argument(b);
                        self.known@.waiting = self.known@.waiting.push(w);
                        assert(self.copies@.take(first_.copies@.len() as int) =~= first_.copies@);
                        self.push_ok(first_, frame, w);
                        reaches_itself(self.fs(), w);
                    }
                    let ghost middle = *self;
                    let control = self.force(b);
                    proof { self.later_twice(middle, first_); }
                    return control;
                }
                Arg::Value(v) => if let (Node::E, true) = (self.store.node(v), self.store.is_literal(a)) {
                    proof {
                        let t = self.at_store().at(a);
                        let bits = leading_bits(t);
                        let end = Term::Call(f, Box::new(Term::E), Box::new(Term::E));
                        is_its_bits(t);
                        copies_bits(self.fs(), f, bits, Term::E, Term::E);
                        reaches_body(self.fs(), end);
                        assert(unfold(self.fs(), end) == Some(Term::E));
                        reaches_after_bits(self.fs(), bits, end, Term::E);
                        reaches_further(self.fs(), self.call_of(f, a, b), with_bits(bits, end), t);
                        reaches_further(self.fs(), self.wanted(), self.call_of(f, a, b), t);
                    }
                    return Return(a);
                },
            }
        }
        if plan.copies {
            if let Node::Bit(..) = self.store.node(a) {
                let head = self.store.skip_bits(a);
                proof {
                    let bits = leading_bits(self.at_store().at(a));
                    let bits_ = choose|bits: Bits| self.at_store().at(a)
                        == #[trigger] with_bits(bits, self.at_store().at(head));
                    leading_bits_are(bits_, self.at_store().at(head));
                    settled_after_bits(self.fs(), bits, self.at_store().at(head));
                    let whole = self.call_of(f, a, b);
                    self.known@.then = self.call_of(f, head, b);
                    assert(self.copies@.take(first_.copies@.len() as int) =~= first_.copies@);
                    self.same_ok(first_);
                    copies_bits(self.fs(), f, bits, self.at_store().at(head), self.argument(b));
                    reaches_further(self.fs(), self.wanted(), whole, with_bits(bits, self.known@.then));
                }
                let ghost there = *self;
                self.copy(a);
                proof {
                    self.copied_may_drop(there, self.bindings@.len() as int, thunks as int);
                    reaches_itself(self.fs(), self.wanted());
                }
                a = head;
            }
        }
        if plan.calls_twice && self.making.is_some() {
            if let Node::Bit(..) = self.store.node(a) {
                // A leap would do all of these calls, and not use any that is remembered.
                self.more = true;
                proof { self.same_ok(first_); }
            }
        }
        let bodies = self.defs[f as usize];
        let (base, step0, step1) = (bodies[0], bodies[1], bodies[2]);
        // A leap may lead to the same function again, and so to another leap.
        // This is where a state machine written in Bloop runs. Only the first
        // call is looked up and remembered, and some later ones.
        let mut first = true;
        loop
            invariant
                self.ok(), self.later(first_), f < self.defs@.len(), self.normal(a),
                self.fs() == first_.fs(), first_ == *old(self),
                self.argument_ok(b, self.thunks@.len() as int),
                self.may_drop(self.bindings@.len() as int, thunks as int),
                reaches(self.fs(), self.wanted(), self.call_of(f, a, b)),
                bodies == self.defs@[f as int],
                base == bodies[0], step0 == bodies[1], step1 == bodies[2],
        {
            let ghost start = *self;
            let ghost whole = self.call_of(f, a, b);
            proof { self.store.grew_nothing(); self.extends_all(start); }
            let (body, v0, needs_b) = match self.store.node(a) {
                Node::E => (base, a, false),
                Node::Bit(bit, rest) => if bit {
                    (step1, rest, plan.strict[1])
                } else {
                    (step0, rest, plan.strict[0])
                },
                // The call is stuck, once its second argument is normal.
                node => {
                    if let (Node::Var(1), Some(_)) = (node, self.making) {
                        self.more = true;
                    }
                    self.stack.push(Frame::Stuck(f, a));
                    proof {
                        let w = self.argument(b);
                        self.known@.waiting = self.known@.waiting.push(w);
                        assert(self.copies@.take(start.copies@.len() as int) =~= start.copies@);
                        self.push_ok(start, Frame::Stuck(f, a), w);
                        reaches_itself(self.fs(), w);
                        assert(self.later(first_));
                    }
                    let ghost middle = *self;
                    let control = self.force(b);
                    proof { self.later_twice(middle, first_); }
                    return control;
                }
            };
            self.memo.leaps.count(f);
            // On its way through a long string, it also looks and remembers now and then. Another
            // call may start further on in the same string, and would go through all of that again.
            let worth = (first || self.store.is_milestone(a)) && !plan.is_simple;
            let call = match b {
                Arg::Value(b) if worth => Some(Call { f, a, b }),
                _ => None,
            };
            if let Some(call) = call {
                let ghost there = *self;
                let known = self.memo.calls.get(&call);
                proof { self.memo_changed(there); }
                if let Some(v) = known {
                    proof {
                        assert(call_known(self.at_store(), self.fs(), call, v));
                        reaches_further(self.fs(), self.wanted(), whole, self.at_store().at(v));
                    }
                    return Return(v);
                }
            }
            let is_lazy = match b {
                Arg::Lazy(_) => true,
                Arg::Value(_) => false,
            };
            let step = self.leap(f, a, b);
            let get_it = match step {
                Step::Need | Step::Unfold => needs_b && is_lazy,
                _ => false,
            };
            proof {
                self.still_may_drop(start, self.bindings@.len() as int, thunks as int);
                self.store.still(*start.store, a);
                self.store.still(*start.store, v0);
                self.same_argument(start, b);
                self.store.grew_twice(*start.store, *first_.store);
            }
            let ghost there = *self;
            let (code, v0, v1) = match step {
                // If the body is certain to need the value of b, get it now. It takes that to
                // leap. And if this didn't, a function that goes over a string would put it
                // off again and again, and keep all of that until the end.
                _ if get_it => {
                    let bindings = self.bindings.len();
                    let frame = Frame::Needed(f, a, bindings, thunks);
                    self.stack.push(frame);
                    proof {
                        let w = self.argument(b);
                        self.known@.waiting = self.known@.waiting.push(w);
                        assert(self.copies@.take(there.copies@.len() as int) =~= there.copies@);
                        self.push_ok(there, frame, w);
                        reaches_itself(self.fs(), w);
                    }
                    let ghost middle = *self;
                    let control = self.force(b);
                    proof { self.later_twice(middle, first_); }
                    return control;
                }
                Step::Leap(code, v0, v1) => (code, v0, v1),
                Step::Again(out, next_a, next_b) => {
                    proof {
                        self.known@.then = with_bits(
                            leading_bits(self.at_store().at(out)), self.call_of(f, next_a, next_b));
                        assert(self.copies@.take(there.copies@.len() as int) =~= there.copies@);
                        self.goes_to(there, whole);
                    }
                    self.remember(call, thunks);
                    let ghost middle = *self;
                    proof {
                        self.known@.then = self.call_of(f, next_a, next_b);
                        assert(self.copies@.take(middle.copies@.len() as int) =~= middle.copies@);
                        self.same_ok(middle);
                        reaches_itself(self.fs(), self.wanted());
                    }
                    self.copy(out);
                    proof { self.may_drop_nothing(); reaches_itself(self.fs(), self.wanted()); }
                    a = next_a;
                    b = next_b;
                    first = false;
                    thunks = self.thunks.len();
                    continue;
                }
                _ => {
                    proof { self.unfolds_to(f, a, b, body, v0); }
                    (body, v0, b)
                }
            };
            proof {
                self.known@.then = self.with_arguments(code, v0, v1);
                assert(self.copies@.take(there.copies@.len() as int) =~= there.copies@);
                self.goes_to(there, whole);
            }
            self.remember(call, thunks);
            let ghost middle = *self;
            let env = self.bindings.len();
            self.bindings.push(Bindings { v0, v1 });
            proof { self.bound(middle, code, v0, v1, env); }
            return Eval(code, Some(env));
        }
    }

    proof fn same_argument(self, before: Machine<'a>, b: Arg)
        requires self.extends(before), before.argument_ok(b, before.thunks@.len() as int),
        ensures self.argument(b) == before.argument(b), self.fs() == before.fs()
            ==> self.argument_ok(b, self.thunks@.len() as int),
    {
        match b {
            Arg::Value(v) => self.store.still(*before.store, v),
            Arg::Lazy(i) => {
                let n = before.thunks@.len() as int;
                assert(self.known@.thunks.take(n)[i as int] == self.known@.thunks[i as int]);
            }
        }
    }

    /// `copy` leaves what may be dropped.
    proof fn copied_may_drop(self, before: Machine<'a>, b: int, t: int)
        requires
            before.may_drop(b, t), self.same_but_copies(before), self.ok(), before.ok(),
            self.bindings@.len() == b,
            forall|j: int| 0 <= j < self.stack@.len() ==> #[trigger] self.stack@[j] is Copy
                || (j < before.stack@.len() && self.stack@[j] == before.stack@[j]),
        ensures self.may_drop(b, t),
    {
        assert forall|j: int| 0 <= j < self.stack@.len() implies
            self.frame_in(#[trigger] self.stack@[j], b, t) by {
            if !(self.stack@[j] is Copy) { assert(before.frame_in(before.stack@[j], b, t)); }
        }
    }

    /// Once `then` says what `remember` is to leave wanted, that can be called.
    proof fn goes_to(self, before: Machine<'a>, whole: Term)
        requires
            before.ok(), self.same_data(before), self.copies@ == before.copies@,
            self.stack@ == before.stack@, self.known@.waiting == before.known@.waiting,
            reaches(before.fs(), before.wanted(), whole),
            reaches(before.fs(), whole, self.known@.then),
        ensures
            self.ok(), self.fs() == before.fs(), self.wanted() == before.wanted(),
            reaches(self.fs(), self.wanted(), self.known@.then),
    {
        self.same_ok(before);
        reaches_further(self.fs(), self.wanted(), whole, self.known@.then);
    }

    /// A call with a known shape reaches its body.
    /// Whether `fN e x` unfolds to x, as for `append`.
    fn gives_second_at_end(&self, f: u32) -> (yes: bool)
        requires self.ok(), f < self.defs@.len(),
        ensures yes ==> self.fs()[f as int].base == Term::Var(1),
    {
        match self.store.node(self.defs[f as usize][0]) {
            Node::Var(x) => x == 1,
            _ => false,
        }
    }

    /// Whether a call of `fN` with this first argument unfolds to its second one: `and` is
    /// like this if the first one isn't empty, and `append` if it is.
    fn gives_second(&self, f: u32, a: Id) -> (yes: bool)
        requires self.ok(), f < self.defs@.len(), self.normal(a),
        ensures yes ==> forall|t: Term| #[trigger] reaches(
            self.fs(), Term::Call(f, Box::new(self.at_store().at(a)), Box::new(t)), t),
    {
        let bodies = self.defs[f as usize];
        let body = match self.store.node(a) {
            Node::E => bodies[0],
            Node::Bit(bit, _) => if bit { bodies[2] } else { bodies[1] },
            _ => return false,
        };
        let yes = match self.store.node(body) {
            Node::Var(x) => x == 1,
            _ => false,
        };
        proof {
            if yes {
                let fs = self.fs();
                assert(valid_definition(fs[f as int], f as nat));
                assert forall|t: Term| #[trigger] reaches(
                    fs, Term::Call(f, Box::new(self.at_store().at(a)), Box::new(t)), t) by {
                    let call = Term::Call(f, Box::new(self.at_store().at(a)), Box::new(t));
                    assert(unfold(fs, call) == Some(t));
                    reaches_body(fs, call);
                }
            }
        }
        yes
    }

    proof fn unfolds_to(self, f: u32, a: Id, b: Arg, body: Id, v0: Id)
        requires
            self.ok(), f < self.defs@.len(), self.normal(a),
            match self.at_store().at(a) {
                Term::E => body == self.defs@[f as int][0] && v0 == a,
                Term::Bit(bit, rest) => self.at_store().has(v0) && *rest == self.at_store().at(v0)
                    && body == self.defs@[f as int][if bit { 2int } else { 1 }],
                _ => false,
            },
        ensures
            self.normal(v0), code_good(self.at_store(), self.fs(), body),
            reaches(self.fs(), self.call_of(f, a, b), self.with_arguments(body, v0, b)),
    {
        let (fs, t) = (self.fs(), self.call_of(f, a, b));
        let d = fs[f as int];
        let (x, y) = (self.at_store().at(v0), self.argument(b));
        assert(valid_definition(d, f as nat));
        assert(self.at_store().has(self.defs@[f as int][0]));
        match self.at_store().at(a) {
            Term::Bit(bit, _) => {
                body_is_good(self.at_store().at(body), f as nat, true, fs.len());
                assert(unfold(fs, t) == Some(self.with_arguments(body, v0, b)));
            }
            _ => {
                body_is_good(d.base, f as nat, false, fs.len());
                subst_without_v0(d.base, x, y);
            }
        }
        reaches_body(fs, t);
    }

    /// A body's variables were added, and its code is what is left to evaluate.
    proof fn bound(self, before: Machine<'a>, code: Id, v0: Id, v1: Arg, e: usize)
        requires
            before.ok(), code_good(before.at_store(), before.fs(), code), before.normal(v0),
            before.argument_ok(v1, before.thunks@.len() as int),
            before.wanted() == before.with_arguments(code, v0, v1),
            self.at_store() == before.at_store(), self.defs@ == before.defs@, self.vars == before.vars,
            self.end() == before.end(), self.memo == before.memo, self.thunks@ == before.thunks@,
            self.stack@ == before.stack@, self.copies@ == before.copies@,
            self.known@ == before.known@,
            self.bindings@ == before.bindings@.push(Bindings { v0, v1 }),
            e == before.bindings@.len(),
        ensures self.ok(), self.fs() == before.fs(), self.goes_on(Eval(code, Some(e))),
    {
        self.store.grew_nothing();
        assert(self.bindings@.take(before.bindings@.len() as int) =~= before.bindings@);
        assert(self.thunks@.take(before.thunks@.len() as int) =~= before.thunks@);
        assert(self.known@.thunks.take(before.thunks@.len() as int) =~= before.known@.thunks);
        self.still_ok(before);
        self.still_all(before);
        reaches_itself(self.fs(), self.wanted());
    }
}

/// Whether a term has no call twice. If it does, a leap to it could make the
/// evaluator do the same work twice. That isn't about being right.
#[verifier::external_body]
fn shares_nothing(store: &Store, t: Id) -> bool {
    store.shares_nothing(t)
}

impl<'a> Machine<'a> {
    /// The best next step for `fN a b`.
    #[verifier::exec_allows_no_decreases_clause]
    fn leap(&mut self, f: u32, a: Id, b: Arg) -> (step: Step)
        requires
            old(self).ok(), f < old(self).defs@.len(), old(self).normal(a),
            old(self).argument_ok(b, old(self).thunks@.len() as int),
        ensures
            final(self).ok(), final(self).extends(*old(self)), final(self).fs() == old(self).fs(),
            final(self).bindings@ == old(self).bindings@, final(self).wanted() == old(self).wanted(),
            final(self).step_ok(f, old(self).call_of(f, a, b), step),
    {
        let ghost first = *self;
        let plan = self.memo.leaps.plan_of(f);
        let mut length: usize = 2;
        proof { self.store.grew_nothing(); self.extends_all(first); }
        while length > plan.shortest
            invariant
                self.ok(), self.extends(first), self.fs() == first.fs(), first == *old(self),
                self.bindings@ == first.bindings@, self.wanted() == first.wanted(), first.ok(),
                f < self.defs@.len(), first.normal(a), length <= 2,
                first.argument_ok(b, first.thunks@.len() as int),
            decreases length,
        {
            length -= 1;
            // A leap is made from others, but not from itself or longer ones.
            if let Some((g, making)) = self.making {
                if g == f && length >= making {
                    continue;
                }
            }
            proof { self.store.still(*first.store, a); self.same_argument(first, b); }
            if let Some((bits, rest)) = self.store.split_at(a, LENGTHS[length], self.vars[0]) {
                let ghost middle = *self;
                proof {
                    let some = choose|some: Bits| some.len() == LENGTHS[length as int]
                        && self.at_store().at(a) == #[trigger] with_bits(some, self.at_store().at(rest))
                        && self.at_store().at(bits) == with_bits(some, Term::Var(0));
                    leading_bits_are(some, Term::Var(0));
                    settled_after_bits(self.fs(), some, self.at_store().at(rest));
                }
                let step = self.find(f, bits, rest, b, length);
                proof { self.extends_twice(middle, first); }
                match step {
                    Step::Unfold => {}
                    step => return step,
                }
            }
        }
        Step::Unfold
    }

    /// The leap for `fN bits.v0 b`, if it is known or this makes it.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(60)]
    fn find(&mut self, f: u32, bits: Id, rest: Id, given: Arg, length: usize) -> (step: Step)
        requires
            old(self).ok(), f < old(self).defs@.len(), length < 2,
            old(self).at_store().has(bits), old(self).normal(rest),
            old(self).at_store().at(bits)
                == with_bits(leading_bits(old(self).at_store().at(bits)), Term::Var(0)),
            old(self).argument_ok(given, old(self).thunks@.len() as int),
        ensures
            final(self).ok(), final(self).extends(*old(self)), final(self).fs() == old(self).fs(),
            final(self).bindings@ == old(self).bindings@, final(self).wanted() == old(self).wanted(),
            final(self).step_ok(f, Term::Call(
                f,
                Box::new(with_bits(leading_bits(old(self).at_store().at(bits)), old(self).at_store().at(rest))),
                Box::new(old(self).argument(given)),
            ), step),
    {
        let ghost first = *self;
        let ghost lead = leading_bits(self.at_store().at(bits));
        let ghost a = with_bits(lead, self.at_store().at(rest));
        let ghost whole = Term::Call(f, Box::new(a), Box::new(self.argument(given)));
        let v1 = self.vars[1];
        let b = match given {
            Arg::Lazy(i) => {
                proof { assert(self.thunk_ok(i as int)); }
                match self.thunks[i] {
                    Thunk::Done(v) => Arg::Value(v),
                    Thunk::Pending(..) => given,
                }
            }
            b => b,
        };
        let ghost here = Term::Call(f, Box::new(a), Box::new(self.argument(b)));
        proof {
            self.store.grew_nothing();
            self.extends_all(first);
            reaches_itself(self.fs(), a);
            reaches_itself(self.fs(), self.argument(b));
            reaches_in_call(self.fs(), f, a, self.argument(given), a, self.argument(b));
            bits_and_var_are_good(self.fs(), lead, 0);
        }
        let mut parts = Some(self.memo.leaps.plan_of(f).part[length]);
        while let Some(part) = parts
            invariant
                self.ok(), self.extends(first), self.fs() == first.fs(), first == *old(self), first.ok(),
                self.bindings@ == first.bindings@, self.wanted() == first.wanted(),
                f < self.defs@.len(), length < 2, first.at_store().has(bits), first.normal(rest),
                v1 == first.vars[1], first.argument_ok(b, first.thunks@.len() as int),
                lead == leading_bits(first.at_store().at(bits)),
                first.at_store().at(bits) == with_bits(lead, Term::Var(0)),
                only_v0_v1(first.at_store().at(bits)),
                valid_term(first.at_store().at(bits), first.fs().len()),
                settled(first.fs(), first.at_store().at(bits)),
                a == with_bits(lead, first.at_store().at(rest)),
                here == Term::Call(f, Box::new(a), Box::new(first.argument(b))),
                whole == Term::Call(f, Box::new(a), Box::new(first.argument(given))),
                reaches(first.fs(), whole, here),
        {
            parts = part.more();
            proof {
                self.same_argument(first, b);
                self.store.still(*first.store, bits);
                self.store.still(*first.store, rest);
                bits_and_var_are_good(self.fs(), seq![], 1);
            }
            let (top, below) = match (part, b) {
                (Part::Nothing, _) => (v1, b),
                (_, Arg::Lazy(_)) => return Step::Need,
                (Part::Whole, Arg::Value(whole)) => {
                    let fns = self.store.fns(whole);
                    if !self.store.is_closed(whole) || fns > self.defs.len() as u64 {
                        return Step::Unfold;
                    }
                    proof {
                        let t = self.at_store().at(whole);
                        closed_is_good(t);
                        crate::soundness::more_functions(t, fns as nat, self.fs().len());
                        crate::proof::subst_closed(t,
                            map![0u32 => self.at_store().at(rest), 1u32 => t]);
                    }
                    (whole, b)
                }
                (_, Arg::Value(b)) => {
                    let count = if let Part::Front = part { 8 } else { 16 };
                    match self.store.split_at(b, count, v1) {
                        Some((top, below)) => {
                            proof {
                                let some = choose|some: Bits| some.len() == count
                                    && self.at_store().at(b) == #[trigger] with_bits(some, self.at_store().at(below))
                                    && self.at_store().at(top) == with_bits(some, Term::Var(1));
                                settled_after_bits(self.fs(), some, self.at_store().at(below));
                                bits_and_var_are_good(self.fs(), some, 1);
                                leap_shapes(some, self.at_store().at(rest), self.at_store().at(below));
                            }
                            (top, Arg::Value(below))
                        }
                        None => continue,
                    }
                }
            };
            let call = Call { f, a: bits, b: top };
            let ghost there = *self;
            let ghost values = map![0u32 => self.at_store().at(rest), 1u32 => self.argument(below)];
            proof {
                leap_shapes(lead, self.at_store().at(rest), self.argument(below));
                assert(subst(self.at_store().at(top), values) == self.argument(b));
                assert(subst(call_term(self.at_store(), call), values) == here);
            }
            proof { self.memo.ok_tables(self.at_store(), self.fs()); }
            let found = self.memo.leaps.get(call);
            proof { self.memo_changed(there); }
            let mut leap = match found {
                Some(found) => found,
                None => {
                    proof { self.extends_twice(there, first); }
                    return Step::Unfold;
                }
            };
            proof { self.extends_twice(there, first); }
            if let Leap::Wanted(times) = leap {
                let times = if times < u32::MAX { times + 1 } else { times };
                if self.depth == MOST_MAKING || times < part.enough() {
                    return Step::Unfold;
                }
                let ghost there = *self;
                let made = self.make(call, length);
                let ghost then = *self;
                proof { self.memo.ok_tables(self.at_store(), self.fs()); }
                self.memo.leaps.set(call, made);
                leap = made;
                if let (Leap::More, Part::Nothing) = (leap, part) {
                    self.memo.leaps.take_front(f, length);
                }
                proof {
                    self.memo_changed(then);
                    self.extends_twice(there, first);
                    self.extends_twice(then, there);
                    self.extends_twice(there, first);
                }
            }
            let ghost now = *self;
            proof {
                self.store.still(*there.store, rest);
                self.store.still(*there.store, bits);
                self.store.still(*there.store, top);
                self.same_argument(there, below);
                assert(call_term(self.at_store(), call) == call_term(there.at_store(), call));
            }
            if let Leap::To(to) = leap {
                #[cfg(test)]
                {
                    self.memo.leaps.used += 1;
                }
                proof {
                    let t = call_term(self.at_store(), call);
                    reaches_subst(self.fs(), t, self.at_store().at(to), values);
                    reaches_further(self.fs(), whole, here, subst(self.at_store().at(to), values));
                    self.leap_is_ok(f, whole, to, rest, below, values);
                }
                return Step::Leap(to, rest, below);
            }
            if let Leap::Again(out, next) = leap {
                #[cfg(test)]
                {
                    self.memo.leaps.used += 1;
                }
                let ghost (o, n) = (self.at_store().at(out), self.at_store().at(next));
                proof {
                    let t = call_term(self.at_store(), call);
                    reaches_subst(self.fs(), t, o, values);
                    reaches_further(self.fs(), whole, here, subst(o, values));
                    self.leap_is_ok(f, whole, out, rest, below, values);
                    let end = Term::Call(f, Box::new(Term::Var(0)), Box::new(n));
                    crate::proof::subst_with_bits(leading_bits(o), end, values);
                    if no_variables(n) { crate::proof::subst_closed(n, values); }
                    leap_shapes(leading_bits(n), self.at_store().at(rest), self.argument(below));
                }
                let next = if self.store.is_closed(next) {
                    Arg::Value(next)
                } else {
                    match below {
                        Arg::Value(below) => {
                            let new = self.store.copy_bits(next, below);
                            proof {
                                let (bits, head) = choose|bits: Bits, head: Term| !(head is Bit)
                                    && n == #[trigger] with_bits(bits, head)
                                    && self.at_store().at(new) == with_bits(bits, now.at_store().at(below));
                                leading_bits_are(bits, head);
                                settled_after_bits(self.fs(), bits, now.at_store().at(below));
                                self.store_grew(now);
                                self.extends_twice(now, first);
                                self.store.still(*now.store, out);
                                self.store.still(*now.store, rest);
                            }
                            Arg::Value(new)
                        }
                        // The next one needs its value, but may not be certain to.
                        Arg::Lazy(_) => if next.same(&v1) {
                            below
                        } else {
                            return Step::Leap(out, rest, below);
                        },
                    }
                };
                proof {
                    assert(self.at_store().at(out) == o);
                    assert(self.argument(next) == subst(n, values));
                    assert(subst(Term::Var(0), values) == self.at_store().at(rest));
                    assert(reaches(self.fs(), whole, subst(o, values)));
                    self.again_is_ok(f, whole, out, rest, next, n, values);
                }
                return Step::Again(out, rest, next);
            }
        }
        Step::Unfold
    }

    proof fn again_is_ok(
        self, f: u32, t: Term, out: Id, a: Id, b: Arg, next: Term, given: Map<u32, Term>,
    )
        requires
            self.at_store().has(out), self.normal(a),
            self.argument_ok(b, self.thunks@.len() as int),
            goes_again(f, self.at_store().at(out), next),
            subst(Term::Var(0), given) == self.at_store().at(a),
            subst(next, given) == self.argument(b),
            reaches(self.fs(), t, subst(self.at_store().at(out), given)),
        ensures self.step_ok(f, t, Step::Again(out, a, b)),
    {
        let end = Term::Call(f, Box::new(Term::Var(0)), Box::new(next));
        crate::proof::subst_with_bits(leading_bits(self.at_store().at(out)), end, given);
    }

    proof fn leap_is_ok(self, f: u32, t: Term, code: Id, v0: Id, v1: Arg, given: Map<u32, Term>)
        requires
            code_good(self.at_store(), self.fs(), code), self.normal(v0),
            self.argument_ok(v1, self.thunks@.len() as int),
            given == map![0u32 => self.at_store().at(v0), 1u32 => self.argument(v1)],
            reaches(self.fs(), t, subst(self.at_store().at(code), given)),
        ensures self.step_ok(f, t, Step::Leap(code, v0, v1)),
    {
    }

    /// `Leap::Again` for the normal form v of a call of `fN`, if v has that shape.
    fn again(&self, f: u32, v: Id) -> (leap: Option<Leap>)
        requires self.data_ok(), self.normal(v), code_good(self.at_store(), self.fs(), v),
        ensures leap matches Some(leap) ==> leap matches Leap::Again(out, next) && out == v
            && code_good(self.at_store(), self.fs(), next) && self.normal(next)
            && goes_again(f, self.at_store().at(v), self.at_store().at(next)),
    {
        let head = self.store.skip_bits(v);
        if let Node::Call(g, a, b) = self.store.node(head) {
            // This may be a long string. Then there's no need to find its end.
            let is_closed = self.store.is_closed(b);
            let then = if is_closed { b } else { self.store.skip_bits(b) };
            if g == f && a.same(&self.vars[0]) && (is_closed || then.same(&self.vars[1])) {
                proof {
                    let s = self.at_store();
                    let bits = choose|bits: Bits| s.at(v) == #[trigger] with_bits(bits, s.at(head));
                    leading_bits_are(bits, s.at(head));
                    valid_after_bits(bits, s.at(head), self.fs().len());
                    settled_after_bits(self.fs(), bits, s.at(head));
                    if !is_closed {
                        let more = choose|more: Bits| s.at(b) == #[trigger] with_bits(more, s.at(then));
                        leading_bits_are(more, s.at(then));
                    }
                }
                return Some(Leap::Again(v, b));
            }
        }
        None
    }

    /// Makes a leap: normalizes the call, as far as its variables allow.
    #[verifier::exec_allows_no_decreases_clause]
    fn make(&mut self, call: Call, length: usize) -> (leap: Leap)
        requires
            old(self).ok(), call.f < old(self).defs@.len(),
            old(self).normal(call.a), code_good(old(self).at_store(), old(self).fs(), call.a),
            old(self).normal(call.b), code_good(old(self).at_store(), old(self).fs(), call.b),
        ensures
            final(self).ok(), final(self).extends(*old(self)), final(self).fs() == old(self).fs(),
            final(self).bindings@ == old(self).bindings@, final(self).wanted() == old(self).wanted(),
            leap_ok(final(self).at_store(), final(self).fs(), call, leap),
    {
        let ghost first = *self;
        let ghost goal = call_term(self.at_store(), call);
        let depth = if self.depth < MOST_MAKING { self.depth + 1 } else { MOST_MAKING };
        let outcome = run_call(self.store, self.defs, self.memo, self.vars, call, length, depth);
        proof {
            same_functions(first.at_store(), *self.store, self.defs@);
            self.extends_all(first);
            self.still_ok(first);
            self.still_all(first);
        }
        let ghost there = *self;
        if let Outcome::More = outcome {
            return Leap::More;
        }
        if let Outcome::Done(v, work) = outcome {
            if shares_nothing(self.store, v) {
                proof {
                    self.store.still(*first.store, call.a);
                    self.store.still(*first.store, call.b);
                    reaches_good(self.fs(), goal, self.at_store().at(v));
                }
                self.memo.leaps.made(call.f, length, work);
                proof { self.memo_changed(there); self.extends_twice(there, first); }
                return match self.again(call.f, v) {
                    Some(leap) => leap,
                    None => Leap::To(v),
                };
            }
        }
        self.memo.leaps.failed(call.f);
        proof { self.memo_changed(there); self.extends_twice(there, first); }
        Leap::More
    }
}

/// How it went to work out what a leap is to be.
enum Outcome {
    /// The call's normal form, and how much work it took.
    Done(Id, u32),
    /// It depends on more of the second argument.
    More,
    /// It took too much work.
    TooMuch,
}

/// The normal form of a call that a leap of some length is to be made for.
#[verifier::exec_allows_no_decreases_clause]
fn run_call(
    store: &mut Store, defs: &[Def], memo: &mut Memo, vars: [Id; 2],
    call: Call, length: usize, depth: u32,
) -> (outcome: Outcome)
    requires
        old(store).ok(), defs_ok(*old(store), defs@), call.f < defs@.len(),
        old(memo).ok(*old(store), functions(*old(store), defs@)),
        old(store).has(vars[0]), old(store).at(vars[0]) == Term::Var(0), vars[0].word() == 1,
        old(store).has(vars[1]), old(store).at(vars[1]) == Term::Var(1), vars[1].word() == 1,
        old(store).has(call.a), old(store).has(call.b),
        settled(functions(*old(store), defs@), old(store).at(call.a)),
        settled(functions(*old(store), defs@), old(store).at(call.b)),
    ensures
        final(store).ok(), final(store).grew(*old(store)),
        final(memo).ok(*final(store), functions(*final(store), defs@)),
        outcome matches Outcome::Done(v, _) ==> value_of(*final(store), functions(*final(store), defs@),
            call_term(*old(store), call), v),
{
    let ghost first = *store;
    let ghost goal = call_term(first, call);
    let mut m = Machine::new(store, defs, memo, vars);
    m.making = Some((call.f, length));
    m.depth = depth;
    proof {
        m.known@.goal = goal;
        reaches_itself(m.fs(), goal);
        m.store.grew_nothing();
        m.may_drop_nothing();
    }
    let ghost start = m;
    let mut control = m.apply(call.f, call.a, Arg::Value(call.b), 0);
    let mut work = 0;
    let mut done: Option<Id> = None;
    while work < MOST_WORK && done.is_none() && !m.more
        invariant
            m.ok(), m.known@.goal == goal, m.defs@ == defs@, m.at_store().grew(first),
            m.end() == start.end(),
            match done {
                None => m.goes_on(control),
                Some(v) => value_of(m.at_store(), m.fs(), goal, v),
            },
        decreases MOST_WORK - work,
    {
        let ghost before = *m.store;
        done = m.step(&mut control);
        proof { m.at_store().grew_twice(before, first); }
        work += 1;
    }
    if m.more {
        return Outcome::More;
    }
    match done {
        Some(v) => Outcome::Done(v, work),
        None => Outcome::TooMuch,
    }
}

/// The normal form of `t`, unfolding calls of the functions in `defs`.
#[verifier::exec_allows_no_decreases_clause]
pub fn normalize(store: &mut Store, defs: &[Def], memo: &mut Memo, t: Id) -> (r: Id)
    requires
        old(store).ok(), defs_ok(*old(store), defs@), defs@.len() < u32::MAX,
        old(memo).ok(*old(store), functions(*old(store), defs@)),
        old(store).has(t), valid_term(old(store).at(t), defs@.len()),
    ensures
        final(store).ok(), final(store).grew(*old(store)), final(store).has(r),
        defs_ok(*final(store), defs@),
        functions(*final(store), defs@) == functions(*old(store), defs@),
        final(memo).ok(*final(store), functions(*final(store), defs@)),
        normal_form(functions(*final(store), defs@), old(store).at(t), final(store).at(r)),
{
    let ghost first = *store;
    memo.leaps.plan(store, defs);
    let v0 = store.var(0);
    let ghost second = *store;
    let v1 = store.var(1);
    proof {
        store.still(second, v0);
        store.grew_twice(second, first);
        same_functions(first, *store, defs@);
        memo.still(first, *store, functions(first, defs@));
        store.still(first, t);
    }
    let ghost ready = *store;
    let mut m = Machine::new(store, defs, memo, [v0, v1]);
    let mut control = Eval(t, None);
    proof {
        m.known@.goal = first.at(t);
        reaches_itself(m.fs(), first.at(t));
        m.store.grew_nothing();
    }
    let ghost start = m;
    let mut done: Option<Id> = None;
    while done.is_none()
        invariant
            m.ok(), m.known@.goal == first.at(t), m.defs@ == defs@,
            m.at_store().grew(ready), m.end() == start.end(),
            match done {
                None => m.goes_on(control),
                Some(v) => value_of(m.at_store(), m.fs(), first.at(t), v),
            },
    {
        let ghost before = *m.store;
        done = m.step(&mut control);
        proof { m.at_store().grew_twice(before, ready); }
    }
    let v = done.unwrap();
    proof {
        m.at_store().grew_twice(ready, first);
        same_functions(first, m.at_store(), defs@);
        settled_is_normal(m.fs(), first.at(t), m.at_store().at(v));
    }
    v
}

} // verus!

impl Memo {
    /// How often each function was unfolded, or leaped with.
    pub fn steps(&self) -> Vec<u64> {
        self.leaps.by_function()
    }
}
