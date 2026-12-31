//! Asking a list for item number n, by halves, gives the same as counting.

use crate::strings::{Strings, and, app, inside_if, not, tagged, yes};
use bloop::{Command, Tail, Term};
use bloop_named_text::functions::*;
use bloop_prove::*;
use bloop_raw_text::functions::{CODE, EQUAL, SUCC, TAIL, UNPAIR};

/// The state of `half` at the start of an item, if that is kept, and if not.
const KEPT: &str = "10000";
const DROPPED: &str = "00000";

/// What the proof is about, as terms.
fn half(x: &Term, state: &str) -> Term {
    call(LIST_HALF, x, &lit(state, &E))
}

fn rest(x: &Term) -> Term {
    call(LIST_REST, x, &lit("0000", &E))
}

fn first(x: &Term) -> Term {
    one(LIST_FIRST, x)
}

pub fn prove() -> Vec<Command> {
    let mut p = Prover::new(bloop_named_text::definitions());
    let strings = Strings::new(&mut p);
    theorems(&mut p, strings).iter().take(5).for_each(|t| p.qed(t));
    p.finish(bloop_named_text::definitions().len()).program
}

/// What is proved about lists and tables: that `item` is right, that `look_up` is, that numbers
/// come back, and that each name is fine if all are, for functions and theorems.
///
/// The last one is for other proofs: how many bits `each` gives at least if there is an item.
pub fn theorems(p: &mut Prover, strings: Strings) -> Vec<Thm> {
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    let bits = |n: usize, width: usize| format!("{n:0width$b}");
    // The facts are about all states within an item. Any string says which one, by its first
    // bits, so that there are no strings for which a fact isn't true.
    let states = |p: &mut Prover, width: usize, state: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (0..1 << width).map(|n| (bits(n, width), state(n))).collect();
        p.table(&rows, &state(0))
    };
    // The first item of the kept half is that of the list. In an item, 3 bits say how much of a
    // group was read.
    let at_half = states(p, 3, &|n| lit(&format!("10{}", bits(n, 3)), &E));
    let at_first = states(p, 3, &|n| lit(&"1".repeat((8 - n) % 8), &E));
    let next = states(p, 3, &|n| lit(&bits((n + 1) % 8, 3), &E));
    let inside = states(p, 3, &|n| if n == 0 { E } else { lit("1", &E) });
    let follow = p.define(|f| {
        let more = call(f, &V0, &one(next, &V1));
        let inside = one(inside, &V1);
        [E, and(&inside, &lit("0", &more)), app(&and(&inside, &lit("1", &E)), &more)]
    });
    let l = call(LIST_FIRST, &call(LIST_HALF, &V0, &one(at_half, &V1)), &one(at_first, &V1));
    let r = call(LIST_FIRST, &V0, &one(at_first, &V1));
    let t = p.both(follow, &V1, &l, &r, &[(1, 3)]);
    let first_of_half = at_start(p, &t);
    p.rule(first_of_half);

    // Without its first item, the kept half is the other half of the list without that. And the
    // other half is the kept one of the list without its first item. For these, a bit says if
    // the end of the item is read, and 3 more how much of a group.
    let next = [0, 1].map(|b| {
        states(p, 4, &|n| {
            let (end, read) = if n % 8 == 0 { (1 - b, 0) } else { (n / 8, n % 8) };
            lit(&format!("{end}{}", bits((read + 1) % 8, 3)), &E)
        })
    });
    let is_last = states(p, 4, &|n| if n == 15 { lit("1", &E) } else { E });
    let at_rest = states(p, 4, &|n| lit(&bits(n, 4), &E));
    for (state, after) in [("1", DROPPED), ("0", KEPT)] {
        let at_half = states(p, 4, &|n| lit(&format!("{state}{}", bits(n, 4)), &E));
        let follow = p.define(|f| {
            let last = one(is_last, &V1);
            let step = |b: usize| {
                let more = call(f, &V0, &one(next[b], &V1));
                app(&and(&last, &half(&V0, after)), &and(&not(&last), &more))
            };
            [E, step(0), step(1)]
        });
        let halved = call(LIST_HALF, &V0, &one(at_half, &V1));
        let l = if after == DROPPED { call(LIST_REST, &halved, &one(at_rest, &V1)) } else { halved };
        let r = half(&call(LIST_REST, &V0, &one(at_rest, &V1)), after);
        let t = p.both(follow, &V1, &l, &r, &[(1, 4)]);
        let t = at_start(p, &t);
        p.rule(t);
    }

    // So item u of the kept half is item 2u of the list.
    let follow = p.define(|f| {
        let more = call(f, &V0, &rest(&rest(&V1)));
        [first(&V1), more.clone(), more]
    });
    p.both_rule(
        follow, &V1, &call(LIST_NTH, &V0, &half(&V1, KEPT)), &call(LIST_NTH, &one(DOUBLE, &V0), &V1), &[],
    );
    // The theorem: item number n is the one that counting to n gives.
    let item_is_nth = p.induct(LIST_ITEM, &V1, &call(LIST_NTH, &one(COUNT, &V0), &V1), &[]);
    let look_up = table(p, strings);
    let (among, found) = different(p, strings);
    let (add, counted) = counting(p, strings);
    let bits = exists(p, strings, among, add);
    let item = [&item_is_nth, &found, &counted, &bits];
    let back = numbers_come_back(p, strings, among, item);
    let mut all = vec![item_is_nth.clone(), look_up, back];
    for (names, fine) in [(NAMES_ALL_FUNCTIONS, NAMES_FINE_FUNCTION), (NAMES_ALL_THEOREMS, NAMES_FINE_THEOREM)] {
        let t = each_item_is_fine(p, names, fine, &item_is_nth, &bits);
        all.push(t);
    }
    all.push(bits);
    all
}

/// Looking up a name in a table gives the same as going through the items.
fn table(p: &mut Prover, s: Strings) -> Thm {
    let pair = |a: &Term, b: &Term| s.pair(a, b);
    // What comes after an index code.
    let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &one(AFTER_CODE, &pair(&V0, &V1)), &V1, &[]);

    // What `narrow` does with an entry: a hash, a number, and the rest. This is for both bits
    // that a hash should start with.
    let places = ["start", "hash", "number", "other hash", "other number"];
    let at = |place: &str, bit: &str| format!("{:03b}0{bit}", places.iter().position(|p| *p == place).unwrap());
    let narrow = |x: &Term, place: &str, bit: &str| call(LIST_NARROW, x, &lit(&at(place, bit), &E));
    for bit in ["0", "1"] {
        // It copies the rest of the hash and the number, or skips both.
        for (place, after) in [("hash", "number"), ("number", "start")] {
            let f = p.define(|f| {
                let more = call(f, &V0, &V1);
                [lit("0", &narrow(&V1, after, bit)), lit("10", &more), lit("11", &more)]
            });
            p.both_rule(f, &V1, &narrow(&pair(&V0, &V1), place, bit), &pair(&V0, &narrow(&V1, after, bit)), &[]);
        }
        for (place, after) in [("other hash", "other number"), ("other number", "start")] {
            let f = p.define(|f| [narrow(&V1, after, bit), call(f, &V0, &V1), call(f, &V0, &V1)]);
            p.both_rule(f, &V1, &narrow(&pair(&V0, &V1), place, bit), &narrow(&V1, after, bit), &[]);
        }
    }

    // What `pick` does with an entry: it takes the number if that item is the name, and goes on
    // with the rest otherwise. v4 has the name and the list.
    let pick = |x: &Term, place: &str| call(LIST_PICK, x, &lit(place, &V4));
    for (place, after) in [("100", "110"), ("110", "0")] {
        let f = p.define(|f| {
            let end = call(LIST_PICK, &one(AFTER_CODE, &V1), &lit(after, &one(UNPAIR, &V1)));
            [end, call(f, &V0, &V1), call(f, &V0, &V1)]
        });
        p.both_rule(f, &pair(&V4, &V1), &pick(&pair(&V0, &V1), place), &pick(&V1, after), &[]);
    }
    // The name and the list in v4, and whether item v2 is that name.
    let (name, list) = (one(UNPAIR, &V4), one(AFTER_CODE, &V4));
    let is_it = call(EQUAL, &call(LIST_ITEM, &V2, &list), &name);
    let entry = pair(&V0, &pair(&V2, &V3));
    let or = |a: &Term, b: &Term| call(OR, a, b);
    let found = or(&and(&is_it, &lit("1", &V2)), &pick(&V3, "0"));
    p.prove_rule(&pick(&entry, "0"), &found, &[(0, 1)]);

    let (entry, other) = (pair(&V0, &pair(&V2, &V3)), pair(&V1, &pair(&V2, &V3)));
    let not_it = not(&is_it);
    p.prove_rule(&and(&not(&V0), &or(&and(&V0, &V1), &V2)), &and(&not(&V0), &V2), &[(0, 1)]);
    // After the last step, the rest of the hash doesn't matter.
    let steps = LIST_NARROWED - 12..=LIST_NARROWED;
    p.prove_rule(&call(LIST_NARROWED - 12, &V0, &V1), &V1, &[(0, 1)]);
    for f in steps.skip(1) {
        // Nothing is left of an empty table.
        p.prove_rule(&call(f, &V0, &E), &E, &[(0, 1)]);
        let narrowed = |x: &Term| pick(&call(f, &V0, x), "0");
        // An entry that has the wanted hash is kept, and found if the item is right.
        let t = p.prove(&narrowed(&entry), &or(&and(&is_it, &lit("1", &V2)), &narrowed(&V3)), &[(0, 1)]);
        p.rule(t);
        // If it isn't, no entry makes a difference.
        let t = p.prove(&and(&not_it, &narrowed(&other)), &and(&not_it, &narrowed(&V3)), &[(0, 1), (1, 1)]);
        // Simplified, an entry with nothing left of its hash looks different.
        let nothing_left = p.inst(&t, &[(1, E)]);
        let nothing_left = p.simplify(&nothing_left);
        p.rule(nothing_left);
        p.rule(t);
    }

    // So for the entry of an item, it's found if that is the name, and otherwise it makes no
    // difference. If they are the same, they have the same hash. That's all that has to be
    // known about hashes.
    let hashed = |x: &Term| one(LIST_HASH, x);
    let item = call(LIST_ITEM, &V2, &list);
    let look = |x: &Term| pick(&call(LIST_NARROWED, &hashed(&name), x), "0");
    let entry_of = |x: &Term| look(&pair(&hashed(x), &pair(&V2, &V3)));
    let (a, b) = (Term::var(5), Term::var(6));
    let either = p.prove(&or(&and(&V0, &V1), &and(&not(&V0), &V1)), &V1, &[(0, 1)]);
    // The item is the name if they are equal, and itself otherwise.
    let replaced = |c: &Term, a: &Term, b: &Term| or(&and(c, b), &and(&not(c), a));
    let same = p.replace();
    let same = p.inst(&same, &[(0, item.clone()), (1, name.clone())]);
    let split = p.inst(&either, &[(0, is_it.clone()), (1, item.clone())]);
    let split = p.sym(&split);
    let same = p.within(&or(&HOLE, &and(&not_it, &item)), &same);
    let is_replaced = p.trans(&split, &same);
    // With that in place of the item, the rest is only about whether they are equal.
    let entry = p.within(&entry_of(&HOLE), &is_replaced);
    let whole = p.inst(&either, &[(0, is_it.clone()), (1, entry.r.as_ref().clone())]);
    let whole = p.sym(&whole);
    // If they are equal:
    let l = and(&V0, &entry_of(&replaced(&V0, &a, &name)));
    let r = and(&V0, &entry_of(&name));
    let if_equal = p.prove(&l, &r, &[(0, 1)]);
    let if_equal = p.inst(&if_equal, &[(0, is_it.clone()), (5, item.clone())]);
    // And if not:
    let l = and(&not(&V0), &entry_of(&replaced(&V0, &a, &name)));
    let r = and(&not(&V0), &entry_of(&a));
    let if_not = p.prove(&l, &r, &[(0, 1)]);
    let if_not = p.inst(&if_not, &[(0, is_it.clone()), (5, item.clone())]);
    let first = p.within(&or(&HOLE, &and(&not_it, &entry_of(&replaced(&is_it, &item, &name)))), &if_equal);
    let second = p.within(&or(&and(&is_it, &entry_of(&name)), &HOLE), &if_not);
    let t = p.trans(&entry, &whole);
    let t = p.trans(&t, &first);
    let t = p.trans(&t, &second);
    // Both parts are known.
    let known = p.simp(&t.r);
    let t = p.trans(&t, &known);
    let last = p.prove(
        &or(&and(&V0, &or(&and(&V0, &lit("1", &V2)), &V1)), &and(&not(&V0), &V1)),
        &or(&and(&V0, &lit("1", &V2)), &V1), &[(0, 1)],
    );
    let last = p.inst(&last, &[(0, is_it.clone()), (1, look(&V3))]);
    let t = p.trans(&t, &last);
    // The name and the list as they are when this is used.
    let t = p.inst(&t, &[(4, pair(&a, &b))]);
    let t = p.simplify(&t);
    p.rule(t);

    // The theorem, for the items from any number on. v1 has that number, the name and the list.
    let after = |x: &Term| one(AFTER_CODE, x);
    let (number, name, list) = (one(UNPAIR, &V1), one(UNPAIR, &after(&V1)), after(&after(&V1)));
    let built = call(LIST_BUILD, &V0, &pair(&number, &list));
    let found = call(LIST_NARROWED, &hashed(&name), &built);
    let t = p.induct(LIST_INDEX, &V1, &call(LIST_PICK, &found, &lit("0", &pair(&name, &list))), &[]);
    // For the table of a list, that is from 0 on. A pair with e is a 0 before the other part.
    let from_0 = lit("0", &pair(&V0, &V1));
    let index = call(LIST_INDEX, &one(LIST_EACH, &V1), &from_0);
    let t = p.inst(&t, &[(0, one(LIST_EACH, &V1)), (1, from_0)]);
    let t = p.simplify(&t);
    let table = call(LIST_BUILD, &one(LIST_EACH, &V0), &lit("0", &V0));
    p.prove_rule(&one(LIST_TABLE, &V0), &table, &[(0, 1)]);
    let look_up = call(LIST_LOOK_UP, &V0, &pair(&one(LIST_TABLE, &V1), &V1));
    let is_found = p.prove(&look_up, &t.r, &[(0, 1)]);
    let t = p.sym(&t);
    let t = p.trans(&is_found, &t);
    assert_eq!(*t.r, index);
    t
}

/// A fact about all states within an item, for its start.
fn at_start(p: &mut Prover, t: &Thm) -> Thm {
    let t = p.inst(t, &[(1, E)]);
    p.simplify(&t)
}

/// If each item is found with its own number, that's true for any number that was tried.
///
/// This also gives the function for whether a number is among those.
fn different(p: &mut Prover, s: Strings) -> (u32, Thm) {
    let pair = |a: &Term, b: &Term| s.pair(a, b);
    let or = |a: &Term, b: &Term| call(OR, a, b);
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    // v1 has some number n, the next number that is tried, and the table and the list.
    let (n, next, both) = (part(&V1), part(&after(&V1)), after(&after(&V1)));
    let is_found = |n: &Term| {
        let item = call(LIST_ITEM, n, &after(&both));
        call(EQUAL, &call(LIST_LOOK_UP, &item, &both), &lit("1", n))
    };
    let more = pair(&n, &pair(&one(SUCC, &next), &both));
    // Whether n is among the numbers that are tried, one for each bit of v0, and whether that
    // one was found.
    let is_n = call(EQUAL, &next, &n);
    let choose = |a: &Term, b: &Term| or(&and(&is_n, a), &and(&not(&is_n), b));
    let [among, found] = [yes(), is_found(&next)].map(|now| {
        let f = p.define(|f| {
            let go = choose(&now, &call(f, &V0, &more));
            [E, go.clone(), go]
        });
        call(f, &V0, &V1)
    });
    let all = |next: &Term| call(LIST_TRY_FROM, &V0, &pair(next, &both));
    let t = p.with_local_rules(|p| {
        // If two numbers are equal, one is found if the other is.
        let [a, b, c] = [V2, V3, V4];
        let found_in_v4 = |n: &Term| {
            let item = call(LIST_ITEM, n, &after(&c));
            call(EQUAL, &call(LIST_LOOK_UP, &item, &c), &lit("1", n))
        };
        let same = p.replace();
        let same = p.inst(&same, &[(0, a.clone()), (1, b.clone())]);
        let same = inside_if(p, OR, &call(EQUAL, &a, &b), &a, &b, &same, &found_in_v4(&HOLE));
        p.split_on(|t| matches!(t, Tail::Call(EQUAL, ..)));
        // If all are found, that one is.
        let later = all(&one(SUCC, &next));
        let f = p.define(|f| {
            let later = choose(&and(&later, &yes()), &call(f, &V0, &more));
            let go = and(&is_found(&next), &later);
            [E, go.clone(), go]
        });
        let when = |t: &Term| and(&all(&next), &and(t, &yes()));
        let all_found = p.both(f, &V1, &when(&found), &when(&among), &[]);
        p.rule(same);
        // So the one that is n was found exactly if n is found.
        let n_found = {
            let item = call(LIST_ITEM, &n, &after(&both));
            call(EQUAL, &call(LIST_LOOK_UP, &item, &both), &lit("1", &n))
        };
        let f = p.define(|f| {
            let go = choose(&n_found, &call(f, &V0, &more));
            [E, go.clone(), go]
        });
        let one_found = p.both(f, &V1, &found, &and(&among, &n_found), &[]);
        let t = p.within(&and(&all(&next), &and(&HOLE, &yes())), &one_found);
        let t = p.sym(&t);
        let t = p.trans(&t, &all_found);
        t
    });
    let Tail::Call(among, ..) = among.tail else { unreachable!() };
    (among, t)
}

/// Counting to a number gives that number, if it has no zeros at its end.
///
/// This gives the function that adds a number and as many as something has bits.
pub fn counting(p: &mut Prover, s: Strings) -> (u32, Thm) {
    // v1 plus as many as v0 has bits.
    let add = p.define(|f| {
        let more = call(f, &V0, &one(SUCC, &V1));
        [V1, more.clone(), more]
    });
    let added = |x: &Term, y: &Term| call(add, x, y);
    // Twice as many on twice a number, or on that and one more.
    for b in ["0", "1"] {
        let f = p.define(|f| {
            let more = call(f, &V0, &one(SUCC, &V1));
            [lit(b, &V1), more.clone(), more]
        });
        p.both_rule(f, &V1, &added(&one(DOUBLE, &V0), &lit(b, &V1)), &lit(b, &added(&V0, &V1)), &[]);
    }
    let from_0 = |x: &Term| added(x, &E);
    p.prove_rule(&from_0(&one(DOUBLE, &V0)), &and(&V0, &lit("0", &from_0(&V0))), &[(0, 1)]);
    // Whether a number has no zeros at its end. Then counting to it gives something, if it
    // isn't 0.
    let plain = |x: &Term| one(PLAIN_NUMBER, x);
    let count = one(COUNT, &V0);
    p.prove_rule(&and(&one(DOUBLE, &V0), &V1), &and(&V0, &V1), &[(0, 1)]);
    let (when, when_not_0) = (
        |t: &Term| and(&plain(&V0), t),
        |t: &Term| and(&V0, &and(&plain(&V0), t)),
    );
    let f = p.define(|f| [E, call(f, &V0, &V1), and(&plain(&V0), &yes())]);
    let counts = p.both(f, &V1, &when_not_0(&and(&count, &yes())), &when_not_0(&yes()), &[]);
    // So that isn't a condition any more.
    let condition = and(&V0, &plain(&V0));
    let grouped = |t: &Term| and(&condition, t);
    let from = p.prove(&grouped(&and(&count, &yes())), &counts.l, &[]);
    let to = p.prove(&grouped(&yes()), &counts.r, &[]);
    let to = p.sym(&to);
    let counts = p.trans(&from, &counts);
    let counts = p.trans(&counts, &to);
    let t = inside_if(p, OR, &condition, &and(&count, &yes()), &yes(), &counts, &tagged(&and(&HOLE, &V1)));
    let t = p.simplify(&t);
    p.rule(t);
    let f = p.define(|f| {
        let then = |b: &str| call(s.then, &call(f, &V0, &V1), &lit(b, &E));
        [yes(), and(&V0, &then("0")), then("1")]
    });
    let t = p.both(f, &V1, &when(&tagged(&from_0(&count))), &when(&tagged(&V0)), &[]);
    (add, t)
}

/// If a list has an item number n, that's among the numbers that are tried.
fn exists(p: &mut Prover, s: Strings, among: u32, add: u32) -> Thm {
    let pair = |a: &Term, b: &Term| s.pair(a, b);
    // Counting up from any number comes by all that are at most as many more as there are bits
    // before the last one. v1 has the number, v2 more bits, and v3 the table and the list.
    let ones = p.define(|f| [E, lit("1", &one(f, &V0)), lit("1", &one(f, &V0))]);
    let ones = |x: &Term| one(ones, x);
    let f = p.define(|f| {
        let next = one(SUCC, &V1);
        let is_n = call(EQUAL, &V1, &call(add, &V0, &next));
        let go = call(OR, &and(&is_n, &yes()), &and(&not(&is_n), &call(f, &V0, &next)));
        [yes(), go.clone(), go]
    });
    let sum = call(add, &V0, &V1);
    let numbers = pair(&sum, &pair(&V1, &V3));
    let l = call(among, &app(&ones(&V0), &lit("1", &V2)), &numbers);
    // Two strings are equal, or they aren't.
    let or = |a: &Term, b: &Term| call(OR, a, b);
    let t = p.prove(&or(&and(&V0, &yes()), &and(&not(&V0), &yes())), &yes(), &[(0, 1)]);
    let t = p.inst(&t, &[(0, call(EQUAL, &V0, &V1))]);
    let t = p.simplify(&t);
    p.rule(t);
    let t = p.with_local_rules(|p| {
        p.split_on(|t| matches!(t, Tail::Call(EQUAL, ..)));
        p.both(f, &V1, &l, &yes(), &[])
    });
    // From 0, that looks a bit different.
    let from_0 = p.inst(&t, &[(1, E)]);
    let from_0 = p.simplify(&from_0);
    p.rule(from_0);
    p.rule(t);

    // `each` gives a bit for the first item, and then those for the rest.
    let each = |x: &Term| one(LIST_EACH, x);
    let nth = |n: &Term, list: &Term| call(LIST_NTH, n, list);
    let states = |p: &mut Prover, state: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (0..16).map(|n| (format!("{n:04b}"), state(n))).collect();
        p.table(&rows, &state(0))
    };
    let next = [0, 1].map(|b| {
        states(p, &|n| {
            let (end, read) = if n % 8 == 0 { (1 - b, 0) } else { (n / 8, n % 8) };
            lit(&format!("{end}{:03b}", (read + 1) % 8), &E)
        })
    });
    let is_last = states(p, &|n| if n == 15 { yes() } else { E });
    let in_each = states(p, &|n| lit(&format!("1{n:04b}"), &E));
    let in_rest = states(p, &|n| lit(&format!("{n:04b}"), &E));
    let f = p.define(|f| {
        let last = one(is_last, &V1);
        let step = |b: usize| {
            let more = call(f, &V0, &one(next[b], &V1));
            app(&and(&last, &each(&V0)), &and(&not(&last), &more))
        };
        [E, step(0), step(1)]
    });
    p.prove_rule(&each(&V0), &call(LIST_EACH - 1, &V0, &lit("00000", &E)), &[(0, 1)]);
    let l = call(LIST_EACH - 1, &V0, &one(in_each, &V1));
    let r = each(&call(LIST_REST, &V0, &one(in_rest, &V1)));
    let t = p.both(f, &V1, &l, &r, &[(1, 4)]);
    // That's for the first bit of an item, which is a 0 or a 1.
    let mut parts = Vec::new();
    for bits in ["0001", "1001"] {
        let t = p.inst(&t, &[(1, lit(bits, &E))]);
        parts.push(p.simplify(&t));
    }
    parts.into_iter().for_each(|t| p.rule(t));
    // So if there's an item number j, that's at least j + 1 bits.
    let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(nothing, &E, &nth(&V0, &E), &E, &[]);
    let more = lit("11", &each(&rest(&V1)));
    for has_item in [nth(&V0, &rest(&V1)), first(&V1)] {
        let t = p.prove(&and(&has_item, &lit("1", &each(&V1))), &and(&has_item, &more), &[(1, 1)]);
        let t = p.simplify(&t);
        p.rule(t);
    }
    let after = p.define(|f| {
        let more = call(f, &V0, &rest(&V1));
        [each(&rest(&V1)), more.clone(), more]
    });
    let f = p.define(|f| {
        let more = call(s.then, &call(f, &V0, &rest(&V1)), &yes());
        [and(&first(&V1), &lit("11", &each(&rest(&V1)))), more.clone(), more]
    });
    let bits = app(&ones(&V0), &lit("1", &call(after, &V0, &V1)));
    let has_item = nth(&V0, &V1);
    let l = and(&has_item, &tagged(&each(&V1)));
    p.both(f, &V1, &l, &and(&has_item, &tagged(&bits)), &[])
}

/// If all items are different, and n is a number without zeros at its end that has one, then
/// looking that up gives n.
fn numbers_come_back(p: &mut Prover, s: Strings, among: u32, known: [&Thm; 4]) -> Thm {
    let [item_is_nth, found, counted, bits] = known;
    let pair = |a: &Term, b: &Term| s.pair(a, b);
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let untagged = |p: &mut Prover, t: &Thm| {
        let t = p.within(&one(TAIL, &HOLE), t);
        p.simplify(&t)
    };
    // v0 is n, and v1 the list.
    let (count, each) = (one(COUNT, &V0), p.simp(&one(LIST_EACH, &V1)).r.as_ref().clone());
    let both = pair(&one(LIST_TABLE, &V1), &V1);
    let has_item = call(LIST_NTH, &count, &V1);
    let is_among = |n: &Term, each: &Term| call(among, each, &pair(n, &pair(&E, &both)));
    // For an item, n is among the numbers that are tried: there are enough bits, and it's what
    // counting to it gives.
    let bits = p.inst(bits, &[(0, count.clone())]);
    let bits = untagged(p, &bits);
    let counted = untagged(p, counted);
    let Tail::Call(_, plain, sum) = &counted.l.tail else { unreachable!() };
    let (plain, sum) = (plain.as_ref().clone(), sum.as_ref().clone());
    let Tail::Call(_, _, enough) = &bits.r.tail else { unreachable!() };
    let enough = enough.as_ref().clone();
    let is_number = and(&plain, &has_item);
    let on_bits = inside_if(p, OR, &has_item, &each, &enough, &bits, &is_among(&V0, &HOLE));
    let on_bits = p.within(&and(&plain, &HOLE), &on_bits);
    let inside = and(&has_item, &is_among(&HOLE, &enough));
    let on_sum = inside_if(p, OR, &plain, &sum, &V0, &counted, &inside);
    let on_sum = p.sym(&on_sum);
    let t = p.trans(&on_bits, &on_sum);
    let t = p.simplify(&t);
    let among = p.simp(&is_among(&V0, &each)).r.as_ref().clone();
    let from = p.prove(&and(&is_number, &among), &t.l, &[]);
    let to = p.prove(&and(&is_number, &yes()), &t.r, &[]);
    let to = p.sym(&to);
    let t = p.trans(&from, &t);
    let is_among = p.trans(&t, &to);

    // So it's one of those that are found.
    let found = p.inst(found, &[(0, each.clone()), (1, pair(&V0, &pair(&E, &both)))]);
    let found = p.simplify(&found);
    let Tail::Call(_, all, rest) = &found.l.tail else { unreachable!() };
    let Tail::Call(_, _, is_right) = &rest.tail else { unreachable!() };
    let (all, is_right) = (all.as_ref().clone(), is_right.as_ref().clone());
    let mut without = |t: &Term| {
        let inside = and(&all, &and(&HOLE, t));
        inside_if(p, OR, &is_number, &among, &yes(), &is_among, &inside)
    };
    let (first, last) = (without(&is_right), without(&yes()));
    let first = p.sym(&first);
    let found = p.within(&and(&is_number, &HOLE), &found);
    let last_from = p.prove(&found.r, &last.l, &[]);
    let first_to = p.prove(&first.r, &found.l, &[]);
    let t = p.trans(&first, &first_to);
    let t = p.trans(&t, &found);
    let t = p.trans(&t, &last_from);
    let t = p.trans(&t, &last);
    p.rule_back(item_is_nth);
    let t = p.simplify(&t);
    // As others would say it.
    let start = lit("0", &both);
    let every = call(LIST_TRY_FROM, &one(LIST_EACH, &V1), &start);
    p.prove_rule(&one(LIST_ALL_DIFFERENT, &V1), &every, &[(1, 1)]);
    let item = call(LIST_ITEM, &V0, &V1);
    let found = call(EQUAL, &call(LIST_LOOK_UP, &item, &both), &lit("1", &V0));
    let when = |t: &Term| {
        and(&one(LIST_ALL_DIFFERENT, &V1), &and(&one(PLAIN_NUMBER, &V0), &and(&item, t)))
    };
    let (l, r) = (when(&found), when(&yes()));
    // Only the order of the conditions is different.
    let order = |p: &mut Prover, side: &Term, other: &Term| {
        let conditions: [Term; 4] = [all.clone(), one(PLAIN_NUMBER, &V0), item.clone(), found.clone()];
        let conditions = conditions.map(|t| p.simp(&t).r.as_ref().clone());
        let [a, b, c, d] = [5, 6, 7, 8].map(Term::var);
        let last = if *side == l { &d } else { &yes() };
        let new = and(&a, &and(&b, &and(&c, last)));
        let old = and(&b, &and(&c, &and(&a, last)));
        let t = p.prove(&new, &old, &[(5, 1), (6, 1), (7, 1)]);
        let vars: Vec<_> = (5..9).zip(conditions).collect();
        let t = p.inst(&t, &vars);
        let from = p.prove(side, &t.l, &[]);
        let to = p.prove(&t.r, other, &[]);
        let t = p.trans(&from, &t);
        p.trans(&t, &to)
    };
    let from = order(p, &l, &t.l);
    let to = order(p, &r, &t.r);
    let to = p.sym(&to);
    let t = p.trans(&from, &t);
    p.trans(&t, &to)
}

/// If all items of a list are fine, each one is.
fn each_item_is_fine(p: &mut Prover, all: u32, fine: u32, item_is_nth: &Thm, bits: &Thm) -> Thm {
    // The function that goes over the list is right before the one that starts it.
    let all_from = |x: &Term, list: &Term| call(all - 1, x, list);
    let fine = |x: &Term| one(fine, x);
    // How many there are doesn't matter, as long as there are enough: v0 and one more, and then
    // v2. Those are the bits for a list that has an item number v0.
    let Tail::Call(_, has_item, _) = &bits.l.tail else { unreachable!() };
    let Tail::Call(_, _, enough) = &bits.r.tail else { unreachable!() };
    let mut enough = enough.as_ref().clone();
    enough.bits.remove(0);
    let Tail::Call(append, ones, more) = &enough.tail else { unreachable!() };
    let (ones, mut after) = (ones.as_ref().clone(), more.as_ref().clone());
    after.bits.remove(0);
    let Tail::Call(_, ones_of, _) = &ones.tail else { unreachable!() };
    assert_eq!(**ones_of, V0);
    // Here, v1 has those bits and then the list.
    let (more, list) = (one(UNPAIR, &V1), one(AFTER_CODE, &V1));
    let pair = |a: &Term, b: &Term| app(&one(CODE, a), &lit("0", b));
    let first = one(LIST_FIRST, &list);
    let f = p.define(|f| {
        let step = and(&fine(&first), &call(f, &V0, &pair(&more, &rest(&list))));
        [and(&fine(&first), &and(&all_from(&more, &rest(&list)), &yes())), step.clone(), step]
    });
    let given = all_from(&call(*append, &ones, &lit("1", &more)), &list);
    // It doesn't matter if something is said twice.
    p.prove_rule(&and(&V0, &and(&V1, &and(&V0, &V2))), &and(&V0, &and(&V1, &V2)), &[(0, 1)]);
    let l = and(&given, &and(&fine(&call(LIST_NTH, &V0, &list)), &yes()));
    let t = p.both(f, &V1, &l, &and(&given, &yes()), &[]);
    let t = p.inst(&t, &[(1, pair(&after, &V1))]);
    let t = p.simplify(&t);
    // The list has that many, so it's about all of it.
    let each = p.simp(&one(LIST_EACH, &V1)).r.as_ref().clone();
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let same = p.within(&one(TAIL, &HOLE), bits);
    let same = p.simplify(&same);
    let is_fine = fine(has_item);
    let inside = |t: &Term| and(&all_from(&HOLE, &V1), t);
    let from = inside_if(p, OR, has_item, &each, &enough, &same, &inside(&and(&is_fine, &yes())));
    let to = inside_if(p, OR, has_item, &each, &enough, &same, &inside(&yes()));
    let to = p.sym(&to);
    let t = p.within(&and(has_item, &HOLE), &t);
    let between = p.prove(&from.r, &t.l, &[]);
    let t2 = p.trans(&from, &between);
    let t2 = p.trans(&t2, &t);
    let between = p.prove(&t.r, &to.l, &[]);
    let t = p.trans(&t2, &between);
    let t = p.trans(&t, &to);
    // For item number n, that's the one that counting gives.
    let t = p.inst(&t, &[(0, one(COUNT, &V0))]);
    p.rule_back(item_is_nth);
    let t = p.simplify(&t);
    let (item, everything) = (call(LIST_ITEM, &V0, &V1), one(all, &V1));
    p.prove_rule(&everything, &all_from(&one(LIST_EACH, &V1), &V1), &[(1, 1)]);
    let when = |t: &Term| and(&item, &and(&everything, t));
    let from = p.prove(&when(&and(&fine(&item), &yes())), &t.l, &[]);
    let to = p.prove(&t.r, &when(&yes()), &[]);
    let t = p.trans(&from, &t);
    let t = p.trans(&t, &to);
    t
}
