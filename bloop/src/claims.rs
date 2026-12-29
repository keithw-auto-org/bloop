//! Whether a program proves some claims, whoever made it, and however.

#[cfg(verus_only)]
use crate::check::follows_rules;
use crate::check::{Checking, check_commands};
use crate::decode::{Packed, Stream};
#[cfg(verus_only)]
use crate::decode::Source;
use crate::decode::error;
use crate::store::{Id, Pair, Store};
use crate::table::{Key, Table};
use crate::{Command, Result, Term};
#[cfg(verus_only)]
use crate::{
    eval::functions,
    language::{self, all_true, functions_of, is_true, states},
    proof,
    rules::{valid_definition, valid_term},
    soundness, unfolding,
};
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// What a program defines and states, in some store.
pub struct Said {
    pub functions: Vec<[Id; 3]>,
    pub statements: Vec<Pair>,
    /// Whether each statement only calls functions defined before it.
    pub can_be_understood: bool,
    /// The program that said it.
    #[cfg(verus_only)]
    pub program: Ghost<language::Program>,
}

impl Said {
    pub open spec fn ok(self, store: Store, program: language::Program) -> bool {
        &&& self.functions_ok(store, program)
        &&& forall|i: int| 0 <= i < self.statements@.len()
            ==> self.statement_ok(store, program, #[trigger] self.statements@[i])
        &&& self.can_be_understood ==> understood(program)
        // And none is missing.
        &&& forall|l: language::Term, r: language::Term| #[trigger] states(program, l, r)
            ==> self.has(store, l, r)
    }

    pub open spec fn functions_ok(self, store: Store, program: language::Program) -> bool {
        &&& functions(store, self.functions@) == functions_of(program)
        &&& forall|n: int| 0 <= n < self.functions@.len() ==> {
            let d = #[trigger] self.functions@[n];
            store.has(d[0]) && store.has(d[1]) && store.has(d[2])
        }
    }

    pub open spec fn statement_ok(self, store: Store, program: language::Program, sides: Pair) -> bool {
        let (l, r) = (store.at(sides.0), store.at(sides.1));
        &&& store.has(sides.0) && store.has(sides.1)
        &&& states(program, l, r)
        &&& self.can_be_understood ==> valid_term(l, self.functions@.len())
            && valid_term(r, self.functions@.len())
    }

    pub open spec fn has(self, store: Store, l: language::Term, r: language::Term) -> bool {
        exists|i: int| 0 <= i < self.statements@.len()
            && store.at((#[trigger] self.statements@[i]).0) == l && store.at(self.statements@[i].1) == r
    }

    /// It's still right in a store that has grown.
    proof fn still(self, before: Store, store: Store, program: language::Program)
        requires self.ok(before, program), store.grew(before),
        ensures self.ok(store, program),
    {
        assert forall|n: int| 0 <= n < self.functions@.len() implies {
            let d = #[trigger] self.functions@[n];
            store.has(d[0]) && store.has(d[1]) && store.has(d[2])
                && store.at(d[0]) == before.at(d[0]) && store.at(d[1]) == before.at(d[1])
                && store.at(d[2]) == before.at(d[2])
        } by {
            let d = self.functions@[n];
            store.still(before, d[0]);
            store.still(before, d[1]);
            store.still(before, d[2]);
        }
        assert(functions(store, self.functions@) =~= functions(before, self.functions@));
        assert forall|i: int| 0 <= i < self.statements@.len()
            implies self.statement_ok(store, program, #[trigger] self.statements@[i]) by {
            let sides = self.statements@[i];
            assert(self.statement_ok(before, program, sides));
            store.still(before, sides.0);
            store.still(before, sides.1);
        }
        assert forall|l: language::Term, r: language::Term| #[trigger] states(program, l, r)
            implies self.has(store, l, r) by {
            let i = choose|i: int| 0 <= i < self.statements@.len()
                && before.at((#[trigger] self.statements@[i]).0) == l
                && before.at(self.statements@[i].1) == r;
            assert(self.statement_ok(before, program, self.statements@[i]));
            store.still(before, self.statements@[i].0);
            store.still(before, self.statements@[i].1);
        }
    }
}

/// Whether every statement only calls functions that are defined before it.
pub open spec fn understood(program: language::Program) -> bool {
    forall|i: int| 0 <= i < program.len() ==> understood_at(program, i)
}

pub open spec fn understood_at(program: language::Program, i: int) -> bool {
    let count = functions_of(program.take(i)).len();
    program[i] matches language::Command::Qed(_, l, r) ==> valid_term(l, count) && valid_term(r, count)
}

/// One more command is understood if it is by itself.
proof fn understood_push(program: language::Program, c: language::Command)
    requires
        understood(program),
        c matches language::Command::Qed(_, l, r) ==> valid_term(l, functions_of(program).len())
            && valid_term(r, functions_of(program).len()),
    ensures understood(program.push(c)),
{
    let more = program.push(c);
    assert forall|i: int| 0 <= i < more.len() implies understood_at(more, i) by {
        assert(more.take(i) =~= program.take(i));
        if i < program.len() {
            assert(understood_at(program, i));
        } else {
            assert(program.take(i) =~= program);
        }
    }
}

/// So every statement only calls functions that the program defines.
pub proof fn only_calls_what_is_defined(program: language::Program)
    requires understood(program),
    ensures
        forall|l: language::Term, r: language::Term| #[trigger] states(program, l, r)
            ==> valid_term(l, functions_of(program).len()) && valid_term(r, functions_of(program).len()),
{
    assert forall|l: language::Term, r: language::Term| #[trigger] states(program, l, r)
        implies valid_term(l, functions_of(program).len())
            && valid_term(r, functions_of(program).len()) by {
        let is = |c: language::Command| match c {
            language::Command::Qed(_, a, b) => a == l && b == r,
            _ => false,
        };
        let i = choose|i: int| 0 <= i < program.len() && is(#[trigger] program[i]);
        assert(is(program[i]));
        assert(understood_at(program, i));
        let (some, rest) = (program.take(i), program.skip(i));
        assert(program =~= some + rest);
        functions_in_two(some, rest);
        let (m, n) = (functions_of(some).len(), functions_of(program).len());
        soundness::more_functions(l, m, n);
        soundness::more_functions(r, m, n);
    }
}

pub proof fn functions_in_two(some: language::Program, rest: language::Program)
    ensures functions_of(some + rest) == functions_of(some) + functions_of(rest),
    decreases some.len(),
{
    if some.len() == 0 {
        assert(some + rest =~= rest);
        assert(functions_of(some) + functions_of(rest) =~= functions_of(rest));
    } else {
        functions_in_two(some.drop_first(), rest);
        assert((some + rest).drop_first() =~= some.drop_first() + rest);
        assert(functions_of(some + rest) =~= functions_of(some) + functions_of(rest));
    }
}

/// Whether a program has everything that some claims ask for.
pub open spec fn answers(program: language::Program, claims: language::Program) -> bool {
    &&& understood(claims)
    // It starts with the same functions.
    &&& unfolding::has_more(functions_of(program), functions_of(claims))
    &&& forall|l: language::Term, r: language::Term| #[trigger] states(claims, l, r)
        ==> states(program, l, r)
}

/// A program with one more command states what it did, and what that does.
pub proof fn states_push(program: language::Program, c: language::Command)
    ensures forall|l: language::Term, r: language::Term| #[trigger] states(program.push(c), l, r)
        <==> states(program, l, r) || (c matches language::Command::Qed(_, a, b) && a == l && b == r),
{
    let more = program.push(c);
    assert forall|l: language::Term, r: language::Term| #[trigger] states(more, l, r)
        <==> states(program, l, r)
            || (c matches language::Command::Qed(_, a, b) && a == l && b == r) by {
        let is = |c: language::Command| match c {
            language::Command::Qed(_, a, b) => a == l && b == r,
            _ => false,
        };
        if states(more, l, r) {
            let i = choose|i: int| 0 <= i < more.len() && is(#[trigger] more[i]);
            if i < program.len() { assert(is(program[i])); }
        }
        if states(program, l, r) {
            let i = choose|i: int| 0 <= i < program.len() && is(#[trigger] program[i]);
            assert(is(more[i]));
        }
        if is(c) { assert(is(more[program.len() as int])); }
    }
}

impl Said {
    pub fn new() -> (said: Said)
        ensures
            forall|store: Store| #[trigger] said.ok(store, seq![]),
            said.program@ == Seq::<language::Command>::empty(),
    {
        let ghost none: language::Program = seq![];
        let said = Said {
            functions: Vec::new(),
            statements: Vec::new(),
            can_be_understood: true,
            #[cfg(verus_only)]
            program: Ghost(none),
        };
        proof {
            assert forall|store: Store| #[trigger] said.ok(store, none) by {
                assert(functions(store, said.functions@) =~= functions_of(none));
            }
        }
        said
    }

    /// What is added for one more command is right, if this is what it says.
    proof fn added(self, was: Said, before: Store, store: Store, c: language::Command)
        requires
            was.ok(before, was.program@), store.grew(before), self.program@ == was.program@.push(c),
            self.functions_ok(store, self.program@),
            was.functions@.len() <= self.functions@.len(),
            self.can_be_understood ==> was.can_be_understood,
            self.can_be_understood && c is Qed ==> valid_term(c->Qed_1, functions_of(was.program@).len())
                && valid_term(c->Qed_2, functions_of(was.program@).len()),
            c is Qed ==> self.statements@.len() == was.statements@.len() + 1
                && self.statements@.drop_last() == was.statements@
                && store.has(self.statements@.last().0) && store.has(self.statements@.last().1)
                && store.at(self.statements@.last().0) == c->Qed_1
                && store.at(self.statements@.last().1) == c->Qed_2,
            !(c is Qed) ==> self.statements@ == was.statements@,
        ensures self.ok(store, self.program@),
    {
        let (some, more) = (was.program@, self.program@);
        states_push(some, c);
        was.still(before, store, some);
        if self.can_be_understood { understood_push(some, c); }
        if c is Qed {
            assert(states(more, c->Qed_1, c->Qed_2));
            if self.can_be_understood {
                assert(was.functions@.len() == functions_of(some).len());
                let (m, n) = (functions_of(some).len(), self.functions@.len());
                soundness::more_functions(c->Qed_1, m, n);
                soundness::more_functions(c->Qed_2, m, n);
            }
            assert(self.statement_ok(store, more, self.statements@.last()));
        }
        self.more(was, store, some, more);
    }

    /// Adds what one more command says.
    pub fn add(&mut self, store: &mut Store, command: &Command)
        requires old(store).ok(), old(self).ok(*old(store), old(self).program@),
        ensures
            final(store).ok(), final(store).grew(*old(store)),
            final(self).program@ == old(self).program@.push(proof::command(*command)),
            final(self).ok(*final(store), final(self).program@),
    {
        match command {
            Command::Define(bodies) => self.add_function(store, bodies),
            Command::Qed(_, l, r) => self.add_statement(store, l, r, command),
            _ => {
                let ghost (was, c) = (*self, proof::command(*command));
                proof {
                    store.grew_nothing();
                    self.program@ = self.program@.push(c);
                    soundness::functions_push(was.program@, c);
                    assert(functions_of(self.program@) =~= functions_of(was.program@));
                    self.added(was, *store, *store, c);
                }
            }
        }
    }

    fn add_function(&mut self, store: &mut Store, bodies: &[Term; 3])
        requires old(store).ok(), old(self).ok(*old(store), old(self).program@),
        ensures
            final(store).ok(), final(store).grew(*old(store)),
            final(self).program@ == old(self).program@.push(proof::command(Command::Define(*bodies))),
            final(self).ok(*final(store), final(self).program@),
    {
        let ghost (was, before) = (*self, *store);
        let base = store.add(&bodies[0]);
        let ghost one = *store;
        let step0 = store.add(&bodies[1]);
        let ghost two = *store;
        let step1 = store.add(&bodies[2]);
        self.functions.push([base, step0, step1]);
        proof {
            two.still(one, base);
            store.still(two, base);
            store.still(two, step0);
            two.grew_twice(one, before);
            store.grew_twice(two, before);
            let c = proof::command(Command::Define(*bodies));
            self.program@ = self.program@.push(c);
            soundness::functions_push(was.program@, c);
            was.still(before, *store, was.program@);
            assert(functions(*store, self.functions@) =~= functions_of(self.program@));
            self.added(was, before, *store, c);
        }
    }

    fn add_statement(&mut self, store: &mut Store, l: &Term, r: &Term, _command: &Command)
        requires
            old(store).ok(), old(self).ok(*old(store), old(self).program@),
            proof::command(*_command) matches language::Command::Qed(_, a, b)
                && a == proof::term(*l) && b == proof::term(*r),
        ensures
            final(store).ok(), final(store).grew(*old(store)),
            final(self).program@ == old(self).program@.push(proof::command(*_command)),
            final(self).ok(*final(store), final(self).program@),
    {
        let ghost (was, before) = (*self, *store);
        let l = store.add(l);
        let ghost one = *store;
        let r = store.add(r);
        proof { store.still(one, l); }
        let count = self.functions.len() as u64;
        let (m, n) = (store.fns(l), store.fns(r));
        if m > count || n > count {
            self.can_be_understood = false;
        }
        self.statements.push(Pair(l, r));
        proof {
            store.grew_twice(one, before);
            let c = proof::command(*_command);
            self.program@ = self.program@.push(c);
            assert(self.statements@.drop_last() =~= was.statements@);
            self.added_statement(was, before, *store, c, m as nat, n as nat);
        }
    }

    /// The part of that which is only about what it means.
    proof fn added_statement(
        self, was: Said, before: Store, store: Store, c: language::Command, m: nat, n: nat,
    )
        requires
            was.ok(before, was.program@), store.grew(before), c is Qed,
            self.program@ == was.program@.push(c), self.functions@ == was.functions@,
            self.can_be_understood ==> was.can_be_understood && m <= self.functions@.len()
                && n <= self.functions@.len(),
            valid_term(c->Qed_1, m), valid_term(c->Qed_2, n),
            self.statements@.len() == was.statements@.len() + 1,
            self.statements@.drop_last() == was.statements@,
            store.has(self.statements@.last().0), store.has(self.statements@.last().1),
            store.at(self.statements@.last().0) == c->Qed_1,
            store.at(self.statements@.last().1) == c->Qed_2,
        ensures self.ok(store, self.program@),
    {
        soundness::functions_push(was.program@, c);
        assert(functions_of(self.program@) =~= functions_of(was.program@));
        was.still(before, store, was.program@);
        let count = functions_of(was.program@).len();
        assert(was.functions@.len() == count);
        if self.can_be_understood {
            soundness::more_functions(c->Qed_1, m, count);
            soundness::more_functions(c->Qed_2, n, count);
        }
        self.added(was, before, store, c);
    }
}

/// Collects what a program defines and states, adding its terms to a store.
pub fn said(store: &mut Store, commands: &[Command]) -> (said: Said)
    requires old(store).ok(),
    ensures
        final(store).ok(), final(store).grew(*old(store)),
        said.ok(*final(store), said.program@), said.program@ == proof::program(commands@),
{
    let ghost first = *store;
    let ghost all = proof::program(commands@);
    let mut said = Said::new();
    let count = commands.len();
    let mut i = 0;
    proof {
        store.grew_nothing();
        assert(all.take(0) =~= seq![]);
    }
    while i < count
        invariant
            i <= count, count == commands@.len(), all == proof::program(commands@),
            store.ok(), store.grew(first), said.ok(*store, said.program@),
            said.program@ == all.take(i as int),
        decreases count - i,
    {
        let ghost before = *store;
        said.add(store, &commands[i]);
        proof {
            assert(all.take(i as int).push(proof::command(commands@[i as int])) =~= all.take(i + 1));
            store.grew_twice(before, first);
        }
        i += 1;
    }
    proof { assert(all.take(i as int) =~= all); }
    said
}

impl Said {
    /// After one more command, it's right if what was added is.
    proof fn more(self, before: Said, store: Store, some: language::Program, more: language::Program)
        requires
            before.ok(store, some),
            self.functions_ok(store, more),
            self.can_be_understood ==> understood(more),
            before.functions@.len() <= self.functions@.len(),
            self.can_be_understood ==> before.can_be_understood,
            self.statements@ == before.statements@
                || (self.statements@.len() == before.statements@.len() + 1
                    && self.statements@.drop_last() == before.statements@
                    && self.statement_ok(store, more, self.statements@.last())),
            forall|l: language::Term, r: language::Term| states(some, l, r) ==> #[trigger] states(more, l, r),
            forall|l: language::Term, r: language::Term| #[trigger] states(more, l, r)
                ==> states(some, l, r) || (self.statements@.len() > before.statements@.len()
                    && store.at(self.statements@.last().0) == l
                    && store.at(self.statements@.last().1) == r),
        ensures self.ok(store, more),
    {
        let n = before.statements@.len() as int;
        assert forall|i: int| 0 <= i < self.statements@.len()
            implies self.statement_ok(store, more, #[trigger] self.statements@[i]) by {
            if i < n {
                let sides = before.statements@[i];
                assert(self.statements@[i] == sides) by {
                    if self.statements@.len() > n { assert(self.statements@.drop_last()[i] == self.statements@[i]); }
                }
                assert(before.statement_ok(store, some, sides));
                if self.can_be_understood {
                    let count = self.functions@.len();
                    soundness::more_functions(store.at(sides.0), before.functions@.len(), count);
                    soundness::more_functions(store.at(sides.1), before.functions@.len(), count);
                }
            }
        }
        assert forall|l: language::Term, r: language::Term| #[trigger] states(more, l, r)
            implies self.has(store, l, r) by {
            if states(some, l, r) {
                assert(before.has(store, l, r));
                let i = choose|i: int| 0 <= i < before.statements@.len()
                    && store.at((#[trigger] before.statements@[i]).0) == l
                    && store.at(before.statements@[i].1) == r;
                if self.statements@.len() > n { assert(self.statements@.drop_last()[i] == self.statements@[i]); }
                assert(self.statements@[i] == before.statements@[i]);
            } else {
                assert(self.statements@[n] == self.statements@.last());
            }
        }
    }
}

#[verifier::external_body]
fn no_such_claim(i: usize) -> String {
    format!("the program doesn't state claim {i}")
}

/// Checks that `program` is accepted, and states everything that `claims` does. If
/// those have proofs too, these don't matter, and nor does which theorem a `qed`
/// cites.
///
/// The program may define more functions, and state more. But it has to start
/// with the same functions, since the claims refer to them by number.
///
/// If this accepts it, every claim is true of the functions that the claims
/// themselves define. So nobody has to look at the program.
pub fn check_claims(claims: &[Command], program: Vec<Command>) -> (r: Result<()>)
    ensures r is Ok ==> {
        let (claims, program) = (proof::program(claims@), proof::program(program@));
        &&& all_true(claims)
        // Its functions are well defined, and what it says is about those.
        &&& soundness::valid_functions(functions_of(claims))
        &&& answers(program, claims)
        &&& follows_rules(program)
    },
{
    has_answers(claims, program.as_slice())?;
    let ghost (wanted, given) = (proof::program(claims@), proof::program(program@));
    check_commands(program)?;
    proof { answered(given, wanted); }
    Ok(())
}

/// Checks that a program states every claim, about the same functions. What this
/// uses is gone by the time that the program is checked.
pub fn has_answers(claims: &[Command], program: &[Command]) -> (r: Result<()>)
    ensures r is Ok ==> answers(proof::program(program@), proof::program(claims@)),
{
    // In a store, the same ids are the same terms.
    let mut store = Store::new();
    let claimed = said(&mut store, claims);
    let ghost middle = store;
    let proved = said(&mut store, program);
    proof { claimed.still(middle, store, claimed.program@); }
    compare(&store, &claimed, &proved)
}

/// Compares what some claims and a program say, in the same store.
fn compare(_store: &Store, claimed: &Said, proved: &Said) -> (r: Result<()>)
    requires claimed.ok(*_store, claimed.program@), proved.ok(*_store, proved.program@),
    ensures r is Ok ==> answers(proved.program@, claimed.program@),
{
    let ghost (store, wanted, given) = (*_store, claimed.program@, proved.program@);
    if !claimed.can_be_understood {
        return Err(error("a claim is about a function without a definition"));
    }
    if !starts_with(&proved.functions, &claimed.functions) {
        return Err(error("the program's functions aren't the ones that the claims are about"));
    }
    let mut statements: Table<Pair, ()> = Table::new();
    let mut i = 0;
    while i < proved.statements.len()
        invariant
            i <= proved.statements@.len(), statements.ok(), proved.ok(store, given),
            forall|s: Pair, v: ()| #[trigger] statements.has(s, v)
                ==> states(given, store.at(s.0), store.at(s.1)),
        decreases proved.statements@.len() - i,
    {
        proof { assert(proved.statement_ok(store, given, proved.statements@[i as int])); }
        statements.insert(proved.statements[i], ());
        i += 1;
    }
    let mut i = 0;
    while i < claimed.statements.len()
        invariant
            i <= claimed.statements@.len(), statements.ok(),
            forall|s: Pair, v: ()| #[trigger] statements.has(s, v)
                ==> states(given, store.at(s.0), store.at(s.1)),
            forall|k: int| 0 <= k < i ==> {
                let s = #[trigger] claimed.statements@[k];
                states(given, store.at(s.0), store.at(s.1))
            },
        decreases claimed.statements@.len() - i,
    {
        if statements.get(&claimed.statements[i]).is_none() {
            return Err(no_such_claim(i));
        }
        i += 1;
    }
    proof { found_answers(store, *claimed, wanted, *proved, given); }
    Ok(())
}

/// The same as `check_claims`, for a program in a file. That is read a command at a
/// time, so this only keeps what it defines and states.
pub fn check_claims_in(claims: &[Command], program: Packed) -> (r: Result<()>)
    ensures r is Ok ==> exists|p: language::Program| {
        &&& #[trigger] language::encode(p) == program.all()
        &&& all_true(proof::program(claims@))
        &&& soundness::valid_functions(functions_of(proof::program(claims@)))
        &&& answers(p, proof::program(claims@))
        &&& follows_rules(p)
    },
{
    let mut store = Store::new();
    let claimed = said(&mut store, claims);
    let ghost wanted = proof::program(claims@);
    let mut proved = Said::new();
    let mut checking = Checking::of(program);
    let mut stream = Stream::new(program);
    loop
        invariant
            store.ok(), claimed.ok(store, wanted), claimed.program@ == wanted,
            proved.ok(store, proved.program@), proved.program@ == stream.done(),
            checking.ok(), stream.ok(), stream.bits() == program.all(),
            checking.program() == stream.done(), wanted == proof::program(claims@),
        decreases stream.left(),
    {
        let ghost before = store;
        match stream.next()? {
            Some(command) => {
                proved.add(&mut store, &command);
                proof { claimed.still(before, store, wanted); }
                checking.next(&command)?;
            }
            None => {
                let ghost given = stream.done();
                compare(&store, &claimed, &proved)?;
                proof {
                    checking.all_checked();
                    answered(given, wanted);
                }
                return Ok(());
            }
        }
    }
}

proof fn found_answers(
    store: Store, claimed: Said, wanted: language::Program, proved: Said, given: language::Program,
)
    requires
        claimed.ok(store, wanted), claimed.can_be_understood,
        proved.ok(store, given),
        claimed.functions@.len() <= proved.functions@.len(),
        forall|n: int| 0 <= n < claimed.functions@.len()
            ==> #[trigger] claimed.functions@[n] == proved.functions@[n],
        forall|k: int| 0 <= k < claimed.statements@.len() ==> {
            let s = #[trigger] claimed.statements@[k];
            states(given, store.at(s.0), store.at(s.1))
        },
    ensures answers(given, wanted),
{
    let (fs, all) = (functions_of(wanted), functions_of(given));
    assert forall|n: int| 0 <= n < fs.len() implies fs[n] == all[n] by {
        assert(claimed.functions@[n] == proved.functions@[n]);
        assert(fs[n] == functions(store, claimed.functions@)[n]);
        assert(all[n] == functions(store, proved.functions@)[n]);
    }
    assert(all.take(fs.len() as int) =~= fs);
    assert forall|l: language::Term, r: language::Term| #[trigger] states(wanted, l, r)
        implies states(given, l, r) && valid_term(l, fs.len()) && valid_term(r, fs.len()) by {
        assert(claimed.has(store, l, r));
        let k = choose|k: int| 0 <= k < claimed.statements@.len()
            && store.at((#[trigger] claimed.statements@[k]).0) == l
            && store.at(claimed.statements@[k].1) == r;
        assert(claimed.statement_ok(store, wanted, claimed.statements@[k]));
    }
}

/// If a program has what some claims ask for, and all that it states is true of
/// its functions, then the claims are of theirs.
proof fn answered(program: language::Program, claims: language::Program)
    requires
        answers(program, claims), all_true(program),
        soundness::valid_functions(functions_of(program)),
    ensures all_true(claims), soundness::valid_functions(functions_of(claims)),
{
    let (fs, all) = (functions_of(claims), functions_of(program));
    let more = all.skip(fs.len() as int);
    assert(all =~= fs + more) by {
        assert forall|n: int| 0 <= n < fs.len() implies fs[n] == all[n] by {
            assert(all.take(fs.len() as int)[n] == all[n]);
        }
    }
    assert forall|n: int| 0 <= n < fs.len()
        implies valid_definition(#[trigger] fs[n], n as nat) by {
        assert(valid_definition(all[n], n as nat));
    }
    only_calls_what_is_defined(claims);
    assert forall|l: language::Term, r: language::Term| #[trigger] states(claims, l, r)
        implies is_true(fs, l, r) by {
        assert(states(program, l, r));
        soundness::true_without_more(fs, more, l, r);
    }
}

/// Whether some functions start with others.
fn starts_with(all: &Vec<[Id; 3]>, first: &Vec<[Id; 3]>) -> (r: bool)
    ensures r ==> first@.len() <= all@.len()
        && forall|n: int| 0 <= n < first@.len() ==> #[trigger] first@[n] == all@[n],
{
    if first.len() > all.len() {
        return false;
    }
    let mut i = 0;
    while i < first.len()
        invariant
            i <= first@.len() <= all@.len(),
            forall|n: int| 0 <= n < i ==> #[trigger] first@[n] == all@[n],
        decreases first@.len() - i,
    {
        let (a, b) = (first[i], all[i]);
        if !a[0].same(&b[0]) || !a[1].same(&b[1]) || !a[2].same(&b[2]) {
            return false;
        }
        proof { assert(a =~= b); }
        i += 1;
    }
    true
}

} // verus!
