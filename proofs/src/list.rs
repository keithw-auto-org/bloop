//! Asking a list for item number n, by halves, gives the same as counting.

use crate::strings::{Strings, and, app, not};
use bloop::{Command, Term};
use bloop_named_text::functions::*;
use bloop_prove::*;
use bloop_raw_text::functions::{EQUAL, UNPAIR};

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
    let at_half = states(&mut p, 3, &|n| lit(&format!("10{}", bits(n, 3)), &E));
    let at_first = states(&mut p, 3, &|n| lit(&"1".repeat((8 - n) % 8), &E));
    let next = states(&mut p, 3, &|n| lit(&bits((n + 1) % 8, 3), &E));
    let inside = states(&mut p, 3, &|n| if n == 0 { E } else { lit("1", &E) });
    let follow = p.define(|f| {
        let more = call(f, &V0, &one(next, &V1));
        let inside = one(inside, &V1);
        [E, and(&inside, &lit("0", &more)), app(&and(&inside, &lit("1", &E)), &more)]
    });
    let l = call(LIST_FIRST, &call(LIST_HALF, &V0, &one(at_half, &V1)), &one(at_first, &V1));
    let r = call(LIST_FIRST, &V0, &one(at_first, &V1));
    let t = p.both(follow, &V1, &l, &r, &[(1, 3)]);
    let first_of_half = at_start(&mut p, &t);
    p.rule(first_of_half);

    // Without its first item, the kept half is the other half of the list without that. And the
    // other half is the kept one of the list without its first item. For these, a bit says if
    // the end of the item is read, and 3 more how much of a group.
    let next = [0, 1].map(|b| {
        states(&mut p, 4, &|n| {
            let (end, read) = if n % 8 == 0 { (1 - b, 0) } else { (n / 8, n % 8) };
            lit(&format!("{end}{}", bits((read + 1) % 8, 3)), &E)
        })
    });
    let is_last = states(&mut p, 4, &|n| if n == 15 { lit("1", &E) } else { E });
    let at_rest = states(&mut p, 4, &|n| lit(&bits(n, 4), &E));
    for (state, after) in [("1", DROPPED), ("0", KEPT)] {
        let at_half = states(&mut p, 4, &|n| lit(&format!("{state}{}", bits(n, 4)), &E));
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
        let t = at_start(&mut p, &t);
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
    let t = p.induct(LIST_ITEM, &V1, &call(LIST_NTH, &one(COUNT, &V0), &V1), &[]);
    p.qed(&t);
    table(&mut p, strings);
    p.finish(bloop_named_text::definitions().len()).program
}

/// Looking up a name in a table gives the same as going through the items.
fn table(p: &mut Prover, s: Strings) {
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
    let look_up = call(LIST_LOOK_UP, &V0, &pair(&one(LIST_TABLE, &V1), &V1));
    let is_found = p.prove(&look_up, &t.r, &[(0, 1), (1, 1)]);
    let t = p.sym(&t);
    let t = p.trans(&is_found, &t);
    assert_eq!(*t.r, index);
    p.qed(&t);
}

/// A fact about all states within an item, for its start.
fn at_start(p: &mut Prover, t: &Thm) -> Thm {
    let t = p.inst(t, &[(1, E)]);
    p.simplify(&t)
}
