//! The parser only works out the lowest `INDEX_BITS` bits of a number, from only as
//! many of its lowest digits as those depend on. This proves that it's enough: for
//! the digits of any index, that gives the index.

use super::numerals::{Numerals, digits};
use crate::strings::*;
use bloop::Term;
use bloop_raw_text::functions::*;
use bloop_raw_text::symbols::INDEX_BITS;
use bloop_prove::*;

/// The numeral for the first bits of x, as many as m has.
fn cut(x: &Term, m: &Term) -> Term {
    call(CUT, x, m)
}

fn tail(t: &Term) -> Term {
    one(TAIL, t)
}

fn twice(t: &Term) -> Term {
    one(TWICE, t)
}

fn succ(t: &Term) -> Term {
    one(SUCC, t)
}

/// As many bits as an index has at most.
fn all() -> Term {
    lit(&"1".repeat(INDEX_BITS), &E)
}

/// The parser's value of a list of digits.
pub fn index_value(digits: &Term) -> Term {
    call(VALUE, digits, &all())
}

/// Whether x has at least `INDEX_BITS` bits.
fn long(x: &Term) -> Term {
    (1..INDEX_BITS).fold(x.clone(), |t, _| tail(&t))
}

/// Adds rules for the value of the digits of an index. Also gives two that say of
/// an index, and of its digits, that they are safe if it's short. Those are for
/// undoing the printer.
pub fn keeps_enough(p: &mut Prover, n: &Numerals) -> [Thm; 2] {
    cut_rules(p);
    cut_sum(p);
    cut_product(p);
    value_is_cut(p, n);
    let kept = short_is_kept(p);
    let kept = reversed_is_kept(p, n, &kept);
    safe_index(p, n, &kept)
}

// ----------------------------------------------- Numbers, up to some bits

/// Adds rules for cutting nothing, twice something, and what was cut before.
fn cut_rules(p: &mut Prover) {
    // Nothing is left of a string that is cut to no length.
    let f = p.define(|f| [E, twice(&one(f, &V0)), E]);
    p.both_rule(f, &V1, &cut(&V0, &E), &E, &[]);
    // Twice something is cut like a string that starts with a 0.
    for b in ["0", "1"] {
        let l = cut(&twice(&V0), &lit(b, &V1));
        p.prove_rule(&l, &twice(&cut(&V0, &V1)), &[(0, 1)]);
    }
    p.prove_rule(&succ(&twice(&V0)), &lit("1", &V0), &[(0, 1)]);
    p.prove_rule(&and(&V1, &cut(&V0, &V1)), &cut(&V0, &V1), &[(1, 1)]);
    // Cutting twice is cutting once.
    let f = p.define(|f| {
        let rest = call(f, &V0, &tail(&V1));
        [E, and(&V1, &twice(&rest)), and(&V1, &lit("1", &rest))]
    });
    p.both_rule(f, &V1, &cut(&cut(&V0, &V1), &V1), &cut(&V0, &V1), &[(1, 1)]);
}

/// Adds rules that what is left of x + k only depends on what is left of x, for k
/// up to 10.
fn cut_sum(p: &mut Prover) {
    let rest = tail(&V1);
    let f = p.define(|f| {
        let next = and(&V1, &twice(&call(f, &V0, &rest)));
        [cut(&lit("1", &E), &V1), and(&V1, &lit("1", &cut(&V0, &rest))), next]
    });
    let kept = cut(&V0, &V1);
    let by_one = p.both(f, &V1, &cut(&succ(&kept), &V1), &cut(&succ(&V0), &V1), &[(1, 1)]);
    p.rule(by_one.clone());
    let mut before = by_one.clone();
    let (mut sum, mut sum_kept) = (succ(&V0), succ(&kept));
    for _ in 2..=10 {
        // Adding 1 to what was left before, and to all of it.
        let from = p.inst(&by_one, &[(0, sum_kept.clone())]);
        let from = p.sym(&from);
        let between = p.within(&cut(&succ(&HOLE), &V1), &before);
        let to = p.inst(&by_one, &[(0, sum.clone())]);
        let t = p.trans(&from, &between);
        before = p.trans(&t, &to);
        (sum, sum_kept) = (succ(&sum), succ(&sum_kept));
        let t = p.simplify(&before);
        if t.l != t.r {
            p.rule(t);
        }
    }
}

/// Adds the rule that what is left of ten times x only depends on one bit less of
/// x, since its lowest bit is 0.
fn cut_product(p: &mut Prover) {
    let rest = tail(&V1);
    let f = p.define(|f| {
        let twice = twice(&call(f, &V0, &rest));
        let sum = (0..10).fold(twice.clone(), |t, _| succ(&t));
        [E, and(&V1, &twice), cut(&sum, &V1)]
    });
    let l = cut(&one(TEN, &cut(&V0, &rest)), &V1);
    p.both_rule(f, &V1, &l, &cut(&one(TEN, &V0), &V1), &[(1, 2)]);
}

/// Adds the rule that the parser's value is what is left of the whole value.
fn value_is_cut(p: &mut Prover, n: &Numerals) {
    let t = p.induct(VALUE, &V1, &cut(&one(n.value, &V0), &V1), &[]);
    p.rule(t);
}

// ---------------------------------------------------- What an index keeps

/// Proves that if x has fewer than `INDEX_BITS` bits, nothing is cut from `x 1`.
fn short_is_kept(p: &mut Prover) -> Thm {
    // For any length, and tagged with a 1. These put a bit of x after that.
    let [zero, one_] = [twice(&V0), lit("1", &V0)].map(|t| {
        let after = p.define(|_| [E, E, t.after([true])]);
        distribute(p, |z| one(after, z));
        after
    });
    let fits = and(&V1, &not(&call(DROP, &tail(&V1), &V0)));
    let whole = app(&V0, &lit("1", &E));
    let when = |t: &Term| and(&fits, &t.clone().after([true]));
    let (l, r) = (when(&cut(&whole, &V1)), when(&whole));
    let base = subst(&r, &[(0, E)]);
    let f = p.define(|f| {
        let go = |after| and(&tail(&V1), &one(after, &call(f, &V0, &tail(&V1))));
        [base, go(zero), go(one_)]
    });
    let t = p.both(f, &V1, &l, &r, &[(1, 2)]);
    let t = p.inst(&t, &[(1, all())]);
    let t = p.simplify(&t);
    let t = p.unprefix(TAIL, &t);
    p.simplify(&t)
}

/// The same for the reverse of x, if x has fewer bits. The printer has the bits of
/// an index in reverse, and looks at the length of that.
fn reversed_is_kept(p: &mut Prover, n: &Numerals, kept: &Thm) -> Thm {
    let same_length = as_long_as_its_reverse(p, n);
    let reversed = one(n.s.rev, &V0);
    let kept = p.inst(kept, &[(0, reversed.clone())]);
    let whole = app(&reversed, &lit("1", &E));
    let [l, r] = [&cut(&whole, &all()), &whole].map(|t| {
        let t = p.within(&and(&HOLE, t), &same_length);
        p.simplify(&t)
    });
    let l = p.sym(&l);
    let t = p.trans(&l, &kept);
    p.trans(&t, &r)
}

/// Proves that x is short if its reverse is, and the other way round.
fn as_long_as_its_reverse(p: &mut Prover, n: &Numerals) -> Thm {
    // As many ones as x has bits.
    let ones = p.define(|f| {
        let more = lit("1", &one(f, &V0));
        [E, more.clone(), more]
    });
    let short = |t: &Term, k: &Term| not(&call(DROP, k, t));
    let k = lit(&"1".repeat(INDEX_BITS - 1), &E);
    p.with_local_rules(|p| {
        // Only its length matters for how many bits can be dropped.
        p.prove_rule(&tail(&one(ones, &V0)), &one(ones, &tail(&V0)), &[(0, 1)]);
        let f = p.define(|f| {
            let next = call(f, &V0, &tail(&V1));
            [not(&V1), next.clone(), next]
        });
        let t = p.both(f, &V1, &short(&V1, &V0), &short(&one(ones, &V1), &V0), &[(1, 1)]);
        let by_length = p.inst(&t, &[(0, k), (1, V0)]);
        for b in ["0", "1"] {
            let l = one(ones, &app(&V0, &lit(b, &E)));
            let g = p.define(|g| {
                let more = lit("1", &one(g, &V0));
                [lit("1", &E), more.clone(), more]
            });
            p.both_rule(g, &V1, &l, &lit("1", &one(ones, &V0)), &[]);
        }
        let rev = n.s.rev;
        p.both_rule(ones, &V1, &one(ones, &one(rev, &V0)), &one(ones, &V0), &[]);
        let reversed = p.inst(&by_length, &[(0, one(rev, &V0))]);
        let reversed = p.simplify(&reversed);
        let back = p.simplify(&by_length);
        let back = p.sym(&back);
        p.trans(&reversed, &back)
    })
}

// ----------------------------------------- An index on the printer's stack

/// A name for something about x, which the prover then takes as it is.
fn name(p: &mut Prover, t: &Term) -> (u32, Thm) {
    let shapes = [E, lit("0", &V0), lit("1", &V0)];
    let f = p.define(|_| shapes.map(|x| subst(t, &[(0, x)])));
    (f, p.prove(&one(f, &V0), t, &[(0, 1)]))
}

/// Calls the reverse of x safe if x is short, and otherwise takes nothing instead.
/// With a 1 after it, that always is an index.
///
/// Adds the rule that the value of its digits is right. Gives two more: an index
/// and its digits, as they are on the stacks of the printer and the parser, are
/// the safe ones if x is short, and otherwise something that doesn't matter.
fn safe_index(p: &mut Prover, n: &Numerals, kept: &Thm) -> [Thm; 2] {
    let reversed = one(n.s.rev, &V0);
    let short = not(&long(&V0));
    let given = and(&short, &reversed);
    let index = |x: &Term| app(x, &lit("1", &E));

    // Nothing is cut from a safe index, whether x is short or not.
    let of_either = |t: &Term| app(&and(&V1, t), &and(&not(&V1), &lit("1", &E)));
    let with = [(0, reversed.clone()), (1, short.clone())];
    let l = cut(&index(&and(&V1, &V0)), &all());
    let apart = p.prove(&l, &of_either(&cut(&index(&V0), &all())), &[(1, 1)]);
    let apart = p.inst(&apart, &with);
    let same = p.within(&app(&HOLE, &and(&not(&short), &lit("1", &E))), kept);
    let together = p.prove(&of_either(&index(&V0)), &index(&and(&V1, &V0)), &[(1, 1)]);
    let together = p.inst(&together, &with);
    let t = p.trans(&apart, &same);
    let kept = p.trans(&t, &together);

    // So the value of its digits is right.
    let (safe, is_safe) = name(p, &given);
    let (safe_digits, are_digits) = name(p, &digits(&index(&given)));
    let value = p.within(&index_value(&HOLE), &are_digits);
    let value = p.simplify(&value);
    let kept = p.simplify(&kept);
    let t = p.trans(&value, &kept);
    let back = p.within(&index(&HOLE), &is_safe);
    let back = p.simplify(&back);
    let back = p.sym(&back);
    let t = p.trans(&t, &back);
    p.rule(t);

    let index_itself = as_code(p, &reversed, &|t| t.clone(), safe, &is_safe);
    let its_digits = as_code(p, &reversed, &|t| digits(&index(t)), safe_digits, &are_digits);
    // The index only once its highest bit is known, which x is without.
    [p.within(&app(&HOLE, &lit("11", &V1)), &index_itself), its_digits]
}

/// Proves that something of an index, as pairs of bits, is that of the safe one
/// if x is short, and otherwise something with a name.
fn as_code(
    p: &mut Prover, x: &Term, of: &dyn Fn(&Term) -> Term, safe: u32, is: &Thm,
) -> Thm {
    let code = |t: &Term| one(CODE, t);
    let short = not(&long(&V0));
    let whole = code(&of(x));
    let (_, is_other) = name(p, &whole);
    let either = p.prove(&app(&and(&not(&V1), &V0), &and(&V1, &V0)), &V0, &[(1, 1)]);
    let either = p.inst(&either, &[(0, whole.clone()), (1, long(&V0))]);
    let either = p.sym(&either);
    // If x is short, the safe one is the same.
    let [l, r] = [&and(&V1, &V0), &V0].map(|t| and(&V1, &code(&of(t))));
    let same = p.prove(&r, &l, &[(1, 1)]);
    let same = p.inst(&same, &[(0, x.clone()), (1, short.clone())]);
    let named = p.sym(is);
    let named = p.within(&and(&short, &code(&HOLE)), &named);
    let same = p.trans(&same, &named);
    let first = p.within(&app(&HOLE, &and(&long(&V0), &whole)), &same);
    let short_one = and(&short, &code(&one(safe, &V0)));
    let is_other = p.sym(&is_other);
    let last = p.within(&app(&short_one, &and(&long(&V0), &HOLE)), &is_other);
    let t = p.trans(&either, &first);
    let t = p.trans(&t, &last);
    p.inst(&t, &[(0, one(UNPAIR, &V0))])
}
