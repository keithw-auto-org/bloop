//! Decimal numbers. The printer turns a numeral into a list of digits, by
//! doubling with carries, and prints them. Here, every digit is shown to be at
//! most nine, the list's value to be the numeral, and reading the printed
//! digits to give the list back.

use crate::strings::*;
use bloop::Term;
use bloop_ascii::functions::*;
use bloop_ascii::symbols::INDEX_BITS;
use bloop_prove::*;

/// Functions on digit lists that the proof defines. A digit is that many ones
/// and then a 0, and the first digit is the lowest.
#[derive(Clone, Copy)]
pub struct Numerals {
    /// p is at most nine ones.
    digit: u32,
    /// Every digit of D is one, given that p of the first were already read.
    valid: u32,
    /// The numeral with D’s value, all of it.
    value: u32,
    s: Strings,
}

fn succ(t: &Term) -> Term {
    one(SUCC, t)
}

fn digits(t: &Term) -> Term {
    one(DIGITS, t)
}

impl Numerals {
    pub fn new(p: &mut Prover, s: Strings) -> Numerals {
        // The parser's functions: twice m, m plus k's length, and ten times m. Also
        // the numeral for a list of digits, all of it. The parser only keeps what
        // an index can have: see `keeps_enough`.
        let (double, plus, ten) = (TWICE, PLUS, TEN);
        let value = p.define(|f| [E, one(ten, &one(f, &V0)), succ(&one(f, &V0))]);
        let plus_ten = |t: &Term| call(plus, &lit("1111111111", &E), t);
        let ten_double = one(ten, &one(double, &V0));
        p.prove_rule(&ten_double, &one(double, &one(ten, &V0)), &[(0, 1)]);
        let two_more = succ(&succ(&one(double, &V0)));
        p.prove_rule(&one(double, &succ(&V0)), &two_more, &[(0, 1)]);
        let f = p.define(|f| {
            let twice = one(double, &one(ten, &V0));
            [plus_ten(&E), plus_ten(&twice), one(double, &one(f, &V0))]
        });
        p.both_rule(f, &V1, &one(ten, &succ(&V0)), &plus_ten(&one(ten, &V0)), &[]);
        let t = p.induct(plus, &succ(&V1), &succ(&call(plus, &V0, &V1)), &[]);
        p.rule(t);

        let digit = (0..9).fold(p.define(|_| [yes(), E, E]), |digit, _| {
            p.define(|_| [yes(), E, one(digit, &V0)])
        });
        let valid = p.define(|f| {
            [not(&V1), and(&one(digit, &V1), &one(f, &V0)), call(f, &V0, &lit("1", &V1))]
        });
        let n = Numerals { digit, valid, value, s };

        // The value of D doubled, with p of its first digit already read.
        let twice = p.define(|f| {
            let rest = lit("11", &one(f, &V0));
            [E, rest.clone(), rest]
        });
        let f = p.define(|f| {
            let rest = lit("11", &one(f, &V0));
            [lit("11", &E), rest.clone(), rest]
        });
        let more = app(&one(twice, &V0), &lit("11", &E));
        p.both_rule(f, &V1, &more, &lit("11", &one(twice, &V0)), &[]);
        let sum = call(plus, &one(twice, &V1), &one(double, &one(value, &V0)));
        let valid_doubled = n.doubled(p, twice, valid, [yes(), yes()], |digit_, rest| {
            and(&one(digit, digit_), rest)
        });
        let value_doubled = n.doubled(p, twice, value, [sum.clone(), succ(&sum)], |digit, rest| {
            call(plus, digit, &one(ten, rest))
        });

        // `result_b z` is the result for a carry of b, in a tagged pair z.
        let results = [UNPAIR, AFTER].map(|part| {
            let result = p.define(|_| [E, E, one(part, &V0)]);
            distribute(p, |z| one(result, z));
            result
        });
        let always_yes = call(valid, &V0, &V1);
        p.both_rule(valid, &V1, &and(&always_yes, &yes()), &always_yes, &[(1, 1)]);
        let of_digits = |p: &mut Prover, t: &Thm| {
            let t = p.inst(t, &[(0, digits(&V0)), (1, E)]);
            for result in results {
                let t = p.within(&one(result, &HOLE), &t);
                let t = p.simplify(&t);
                p.rule(t);
            }
        };

        // A numeral's digits are valid. An induction can't assume that for the
        // shorter numeral, so it is about a function, `ok`, that says it is
        // true of the numeral and all the shorter ones.
        of_digits(p, &valid_doubled);
        let ok = p.define(|f| {
            let also = |b| and(&one(f, &V0), &one(valid, &digits(&lit(b, &V0))));
            [yes(), also("0"), also("1")]
        });
        let ok_valid = and(&one(ok, &V0), &one(valid, &digits(&V0)));
        let ok_valid = p.prove(&one(ok, &V0), &ok_valid, &[(0, 1)]);
        let valid_ok = p.sym(&ok_valid);
        for b in ["0", "1"] {
            let longer = one(valid, &call(DOUBLE, &digits(&V0), &lit(b, &E)));
            let t = p.within(&and(&HOLE, &longer), &ok_valid);
            let t = p.simplify(&t);
            let t = p.trans(&t, &valid_ok);
            p.rule(t);
        }
        p.both_rule(s.always, &V1, &one(ok, &V0), &yes(), &[]);
        let t = p.simplify(&ok_valid);
        p.rule_back(&t);

        // Their value is the numeral, without any 0s at its end. The printer
        // only prints numerals that end in a 1.
        of_digits(p, &value_doubled);
        let strip = p.define(|f| {
            let twice = one(double, &one(f, &V0));
            [E, twice.clone(), succ(&twice)]
        });
        let t = p.induct(strip, &V1, &one(value, &digits(&V0)), &[]);
        let t = p.inst(&t, &[(1, E)]);
        p.rule_back(&t);
        let ends_in_1 = app(&V0, &yes());
        p.prove_rule(&one(double, &ends_in_1), &lit("0", &ends_in_1), &[(0, 1)]);
        let f = p.define(|f| {
            let twice = one(double, &one(f, &V0));
            [yes(), twice.clone(), succ(&twice)]
        });
        p.both_rule(f, &V1, &one(strip, &ends_in_1), &ends_in_1, &[]);

        n.has_digits(p, &ends_in_1);
        n
    }

    /// Proves what doubling D with each carry does, if D is valid: that the
    /// pair of `of (double D ...)`, for a carry of 0 and of 1, is `is`.
    ///
    /// At the end of a digit, both come from the same pair for the rest of D,
    /// chosen by the carry out: `with digit rest` gives `of` of a digit
    /// before the rest, from `of` of the rest.
    fn doubled(
        &self,
        p: &mut Prover,
        twice: u32,
        of: u32,
        is: [Term; 2],
        with: impl Fn(&Term, &Term) -> Term,
    ) -> Thm {
        let s = self.s;
        let choose = p.define(|_| [E, one(UNPAIR, &V1), one(AFTER, &V1)]);
        let end_digit = p.define(|_| {
            let total = one(twice, &V1);
            let [a, b] = [total.clone(), lit("1", &total)]
                .map(|t| with(&one(ONES, &t), &call(choose, &one(CARRY, &t), &V0)));
            [E, E, tagged(&s.pair(&a, &b))]
        });
        distribute(p, |z| call(end_digit, z, &V2));
        let valid = call(self.valid, &V0, &V1);
        let [a, b] =
            ["0", "1"].map(|c| one(of, &call(DOUBLE, &V0, &lit(c, &one(twice, &V1)))));
        let l = and(&valid, &tagged(&s.pair(&a, &b)));
        let r = and(&valid, &tagged(&s.pair(&is[0], &is[1])));
        let base = p.simp(&subst(&r, &[(0, E)])).r.as_ref().clone();
        let f = p.define(|f| {
            let end = and(&one(self.digit, &V1), &call(end_digit, &one(f, &V0), &V1));
            [base, end, call(f, &V0, &lit("1", &V1))]
        });
        p.both(f, &V1, &l, &r, &[(1, 11)])
    }

    /// A numeral that ends in a 1 has digits, so its text is theirs.
    fn has_digits(&self, p: &mut Prover, ends_in_1: &Term) {
        let any0 = p.define(|f| [E, yes(), one(f, &V0)]);
        let or = p.define(|_| [V1, yes(), yes()]);
        p.prove_rule(&call(or, &V0, &yes()), &yes(), &[(0, 1)]);
        for f in [any0, NONEMPTY] {
            let g = p.define(|g| {
                let on1 = if f == any0 { call(g, &V0, &V1) } else { yes() };
                [one(f, &V1), yes(), on1]
            });
            let apart = call(or, &one(f, &V0), &one(f, &V1));
            p.both_rule(g, &V1, &one(f, &app(&V0, &V1)), &apart, &[]);
        }
        for f in [any0, NONEMPTY] {
            for (carry, base, is) in [("1", yes(), yes()), ("0", E, one(any0, &V0))] {
                let g = p.define(|g| [base, yes(), call(g, &V0, &app(&V1, &lit("11", &E)))]);
                let l = one(f, &call(DOUBLE, &V0, &lit(carry, &V1)));
                p.both_rule(g, &V1, &l, &is, &[]);
            }
        }
        let g = p.define(|g| [yes(), one(g, &V0), yes()]);
        p.both_rule(g, &V1, &one(any0, &digits(ends_in_1)), &yes(), &[]);
        p.prove_rule(&one(NONEMPTY, &digits(ends_in_1)), &yes(), &[(0, 1)]);
        let has = one(NONEMPTY, &digits(&V0));
        let zero = lit("00001100", &E);
        let text = app(&and(&has, &one(TEXT, &digits(&V0))), &and(&not(&has), &zero));
        p.prove_rule(&one(DECIMAL, &V0), &text, &[(0, 1)]);
    }

    /// Adds the rule for reading a numeral's printed digits, for a function
    /// that reads text: `read t data` is what it gives for the text t, where
    /// `data` begins with the digits read so far, coded by `px`.
    pub fn read_digits(&self, p: &mut Prover, read: impl Fn(&Term, &Term) -> Term) {
        let s = self.s;
        let digit = one(self.digit, &V0);
        // One digit, under another condition v1, with text v2 and data v3.
        let gained = app(&one(CODE, &app(&one(s.rev, &V0), &lit("0", &E))), &V3);
        let l = and(&digit, &and(&V1, &tagged(&read(&app(&one(BYTE, &V0), &V2), &V3))));
        let r = and(&digit, &and(&V1, &tagged(&read(&V2, &gained))));
        let t = p.prove(&l, &r, &[(0, 11)]);
        let t = p.simplify(&t);
        p.rule(t);
        // Before any of a digit is read, nothing is gained.
        let gained = app(&one(CODE, &one(s.rev, &V0)), &V2);
        let l = and(&not(&V0), &tagged(&read(&V1, &gained)));
        let r = and(&not(&V0), &tagged(&read(&V1, &V2)));
        if l != r {
            p.prove_rule(&l, &r, &[(0, 1)]);
        }
        // A valid list. The parameter holds the ones read so far of the
        // current digit, the data, and the text after the digits.
        let [ones, rest] = parts(&V1);
        let [data, t] = parts(&rest);
        let make = |ones: &Term, data: &Term, t: &Term| s.pair(ones, &s.pair(data, t));
        let f = p.define(|f| {
            let end = make(&E, &data, &app(&one(BYTE, &ones), &t));
            [
                and(&not(&ones), &tagged(&read(&t, &data))),
                and(&one(self.digit, &ones), &call(f, &V0, &end)),
                call(f, &V0, &make(&lit("1", &ones), &data, &t)),
            ]
        });
        let valid = call(self.valid, &V0, &ones);
        let text = app(&call(TEXT, &V0, &ones), &t);
        let gained = app(&one(CODE, &app(&one(s.rev, &ones), &V0)), &data);
        let l = and(&valid, &tagged(&read(&text, &data)));
        let r = and(&valid, &tagged(&read(&t, &gained)));
        let t = p.both(f, &V1, &l, &r, &[]);
        // A numeral's.
        let t = p.inst(&t, &[(0, digits(&V0)), (1, make(&E, &V1, &V2))]);
        let t = p.simplify(&t);
        let t = p.unprefix(TAIL, &t);
        p.rule(t);
    }

    /// Proves that the parser's value of a list of digits is right for any index,
    /// though it only keeps the first `INDEX_BITS` bits at each step.
    ///
    /// Adds rules for that. Also gives two that say of an index, and of its digits,
    /// that they are safe if it's short. Those are for undoing the printer.
    pub fn keeps_enough(&self, p: &mut Prover) -> [Thm; 2] {
        let cut = |x: &Term, m: &Term| call(CUT, x, m);
        let tail = |t: &Term| one(TAIL, t);
        let twice = |t: &Term| one(TWICE, t);
        let rest = tail(&V1);
        // Nothing is left of a string that is cut to no length.
        let f = p.define(|f| [E, twice(&one(f, &V0)), E]);
        p.both_rule(f, &V1, &cut(&V0, &E), &E, &[]);
        // Twice something is cut like a string that starts with a 0.
        for b in ["0", "1"] {
            let l = cut(&twice(&V0), &lit(b, &V1));
            p.prove_rule(&l, &twice(&cut(&V0, &V1)), &[(0, 1)]);
        }
        let one_more = |t: &Term| lit("1", t);
        p.prove_rule(&succ(&twice(&V0)), &one_more(&V0), &[(0, 1)]);

        // Cutting twice is cutting once.
        let f = p.define(|f| {
            let rest = call(f, &V0, &rest);
            [E, and(&V1, &twice(&rest)), and(&V1, &one_more(&rest))]
        });
        p.both_rule(f, &V1, &cut(&cut(&V0, &V1), &V1), &cut(&V0, &V1), &[(1, 1)]);

        // What is left of a sum or a product only depends on what is left of its
        // parts: first when adding 1, and then up to 10.
        let f = p.define(|f| {
            let next = and(&V1, &twice(&call(f, &V0, &rest)));
            [cut(&yes(), &V1), and(&V1, &one_more(&cut(&V0, &rest))), next]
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
        let f = p.define(|f| {
            let twice = twice(&call(f, &V0, &rest));
            let sum = (0..10).fold(twice.clone(), |t, _| succ(&t));
            [E, and(&V1, &twice), cut(&sum, &V1)]
        });
        let l = cut(&one(TEN, &kept), &V1);
        p.both_rule(f, &V1, &l, &cut(&one(TEN, &V0), &V1), &[(1, 1)]);

        // So cutting at each step is the same as cutting once, at the end.
        let all = lit(&"1".repeat(INDEX_BITS), &E);
        let t = p.induct(VALUE, &V1, &cut(&one(self.value, &V0), &all), &[]);
        let t = p.inst(&t, &[(1, E)]);
        p.rule(t);

        // And that leaves `x 1` as it is, if x has fewer bits.
        let tagged_after = [twice(&V0), one_more(&V0)].map(|t| {
            let after = p.define(|_| [E, E, t.after([true])]);
            distribute(p, |z| one(after, z));
            after
        });
        let fits = and(&V1, &not(&call(DROP, &tail(&V1), &V0)));
        let whole = app(&V0, &yes());
        let when = |t: &Term| and(&fits, &t.clone().after([true]));
        let (l, r) = (when(&cut(&whole, &V1)), when(&whole));
        let base = subst(&r, &[(0, E)]);
        let f = p.define(|f| {
            let go = |after| and(&tail(&V1), &one(after, &call(f, &V0, &tail(&V1))));
            [base, go(tagged_after[0]), go(tagged_after[1])]
        });
        let t = p.both(f, &V1, &l, &r, &[(1, 2)]);
        let t = p.inst(&t, &[(1, all.clone())]);
        let t = p.simplify(&t);
        let same = p.unprefix(TAIL, &t);
        let same = p.simplify(&same);

        // The printer has the bits of an index in reverse, and looks at the length
        // of that. So say this for the reverse of x, which is as long as x.
        let reversed = |x: &Term| one(self.s.rev, x);
        let long = |t: &Term| (1..INDEX_BITS).fold(t.clone(), |t, _| tail(&t));
        let same_length = self.as_long_as_its_reverse(p);
        let same = p.inst(&same, &[(0, reversed(&V0))]);
        let whole = app(&reversed(&V0), &yes());
        let kept = cut(&whole, &all);
        let short = not(&long(&V0));
        let [l, r] = [&kept, &whole].map(|t| {
            let t = p.within(&and(&HOLE, t), &same_length);
            p.simplify(&t)
        });
        let l = p.sym(&l);
        let t = p.trans(&l, &same);
        let same = p.trans(&t, &r);

        // So it is right for the reverse of x if x is short, and otherwise nothing:
        // that always is an index. Call that `safe x`.
        let given = and(&short, &reversed(&V0));
        let index = |x: &Term| app(x, &yes());
        let split = app(&and(&V1, &cut(&index(&V0), &all)), &and(&not(&V1), &yes()));
        let t = p.prove(&cut(&index(&and(&V1, &V0)), &all), &split, &[(1, 1)]);
        let t = p.inst(&t, &[(0, reversed(&V0)), (1, short.clone())]);
        let right = p.within(&app(&HOLE, &and(&not(&short), &yes())), &same);
        let joined = app(&and(&V1, &index(&V0)), &and(&not(&V1), &yes()));
        let whole = p.prove(&joined, &index(&and(&V1, &V0)), &[(1, 1)]);
        let whole = p.inst(&whole, &[(0, reversed(&V0)), (1, short.clone())]);
        let t = p.trans(&t, &right);
        let kept = p.trans(&t, &whole);

        // Names for things about x, which the prover then takes as they are.
        let name = |p: &mut Prover, t: &Term| {
            let shapes = [E, lit("0", &V0), lit("1", &V0)];
            let f = p.define(|_| shapes.map(|x| subst(t, &[(0, x)])));
            (f, p.prove(&one(f, &V0), t, &[(0, 1)]))
        };
        let (safe, is_safe) = name(p, &given);
        let (safe_digits, are_digits) = name(p, &digits(&index(&given)));
        let t = p.within(&one(VALUE, &HOLE), &are_digits);
        let t = p.simplify(&t);
        let kept = p.simplify(&kept);
        let t = p.trans(&t, &kept);
        let back = p.within(&index(&HOLE), &is_safe);
        let back = p.simplify(&back);
        let back = p.sym(&back);
        let t = p.trans(&t, &back);
        p.rule(t);

        // An index is on the printer's stack as pairs of bits, and so are its digits
        // on the parser's. Say of both that they are the safe ones if x is short.
        let whole = |t: &Term| t.clone();
        let its_digits = |t: &Term| digits(&index(t));
        let of: [(&dyn Fn(&Term) -> Term, u32, Thm); 2] =
            [(&whole, safe, is_safe), (&its_digits, safe_digits, are_digits)];
        let [index, digits] = of.map(|(of, safe, is_safe)| {
            let code = |t: &Term| one(CODE, t);
            let all = code(&of(&reversed(&V0)));
            let (_, is_other) = name(p, &all);
            let either = p.prove(&app(&and(&not(&V1), &V0), &and(&V1, &V0)), &V0, &[(1, 1)]);
            let either = p.inst(&either, &[(0, all.clone()), (1, long(&V0))]);
            let either = p.sym(&either);
            // If x is short, the safe one is the same.
            let [l, r] = [&and(&V1, &V0), &V0].map(|t| and(&V1, &code(&of(t))));
            let same = p.prove(&r, &l, &[(1, 1)]);
            let same = p.inst(&same, &[(0, reversed(&V0)), (1, short.clone())]);
            let named = p.sym(&is_safe);
            let named = p.within(&and(&short, &code(&HOLE)), &named);
            let same = p.trans(&same, &named);
            let first = p.within(&app(&HOLE, &and(&long(&V0), &all)), &same);
            let short_one = and(&short, &code(&one(safe, &V0)));
            let is_other = p.sym(&is_other);
            let last = p.within(&app(&short_one, &and(&long(&V0), &HOLE)), &is_other);
            let t = p.trans(&either, &first);
            let t = p.trans(&t, &last);
            p.inst(&t, &[(0, one(UNPAIR, &V0))])
        });
        // The index only once its highest bit is known, which x is without.
        [p.within(&app(&HOLE, &lit("11", &V1)), &index), digits]
    }

    /// Whether x has at least `INDEX_BITS` bits is the same for its reverse: proves
    /// that for their negations.
    fn as_long_as_its_reverse(&self, p: &mut Prover) -> Thm {
        let tail = |t: &Term| one(TAIL, t);
        // As many ones as x has bits.
        let ones = p.define(|f| {
            let more = lit("1", &one(f, &V0));
            [E, more.clone(), more]
        });
        let long = |t: &Term, k: &Term| not(&call(DROP, k, t));
        let k = lit(&"1".repeat(INDEX_BITS - 1), &E);
        // Only its length matters for how many bits can be dropped.
        p.with_local_rules(|p| {
            p.prove_rule(&tail(&one(ones, &V0)), &one(ones, &tail(&V0)), &[(0, 1)]);
            let f = p.define(|f| {
                let next = call(f, &V0, &tail(&V1));
                [not(&V1), next.clone(), next]
            });
            let t = p.both(f, &V1, &long(&V1, &V0), &long(&one(ones, &V1), &V0), &[(1, 1)]);
            let by_length = p.inst(&t, &[(0, k), (1, V0)]);
            for b in ["0", "1"] {
                let l = one(ones, &app(&V0, &lit(b, &E)));
                let g = p.define(|g| {
                    let more = lit("1", &one(g, &V0));
                    [yes(), more.clone(), more]
                });
                p.both_rule(g, &V1, &l, &lit("1", &one(ones, &V0)), &[]);
            }
            let rev = self.s.rev;
            p.both_rule(ones, &V1, &one(ones, &one(rev, &V0)), &one(ones, &V0), &[]);
            let reversed = p.inst(&by_length, &[(0, one(rev, &V0))]);
            let reversed = p.simplify(&reversed);
            let back = p.simplify(&by_length);
            let back = p.sym(&back);
            p.trans(&reversed, &back)
        })
    }

    /// Adds the rule that `copy (decimal text of n, t) = decimal text of n, copy
    /// t`, for a function of text that gives digits as they are and goes on.
    pub fn copy_digits(&self, p: &mut Prover, copy: impl Fn(&Term) -> Term) {
        let s = self.s;
        // One digit, under another condition v1, after v2 and before v3.
        let digit = one(self.digit, &V0);
        let when = |t: &Term| and(&digit, &and(&V1, &tagged(&app(&V2, t))));
        let byte = |t: &Term| app(&one(BYTE, &V0), t);
        p.prove_rule(&when(&copy(&byte(&V3))), &when(&byte(&copy(&V3))), &[(0, 11)]);
        // The same without anything in front.
        let when = |t: &Term| and(&digit, &and(&V1, &tagged(t)));
        p.prove_rule(&when(&copy(&byte(&V3))), &when(&byte(&copy(&V3))), &[(0, 11)]);
        // A valid list. The parameter is the ones read so far of the current
        // digit, and the text after the digits.
        let [ones, t] = parts(&V1);
        let f = p.define(|f| {
            let end = s.pair(&E, &app(&one(BYTE, &ones), &t));
            [
                and(&not(&ones), &tagged(&copy(&t))),
                and(&one(self.digit, &ones), &call(f, &V0, &end)),
                call(f, &V0, &s.pair(&lit("1", &ones), &t)),
            ]
        });
        let valid = call(self.valid, &V0, &ones);
        let text = call(TEXT, &V0, &ones);
        let l = and(&valid, &tagged(&copy(&app(&text, &t))));
        let r = and(&valid, &tagged(&app(&text, &copy(&t))));
        let t = p.both(f, &V1, &l, &r, &[]);
        let t = p.inst(&t, &[(0, digits(&V0)), (1, s.pair(&E, &V1))]);
        let t = p.simplify(&t);
        let t = p.unprefix(TAIL, &t);
        p.rule(t);
    }
}

/// Adds the rule that the decimal text of any bits has no NUL, even if they
/// aren't a numeral that ends in a 1. The printer writes those too, before it
/// marks the error.
pub fn decimal_is_nul_free(p: &mut Prover) {
    // The text is that of the digits if v0, and otherwise a 0. Then comes v2.
    let zero = lit("00001100", &E);
    let text = and(&V0, &one(TEXT, &digits(&V1)));
    let text = app(&text, &app(&and(&not(&V0), &zero), &V2));
    p.prove_rule(&one(NUL_FREE, &text), &one(NUL_FREE, &V2), &[(0, 1)]);
    p.prove_rule(&and(&V0, &E), &E, &[(0, 1)]);
}

/// Adds rules for the decimal text of any bits, as `decimal_is_nul_free` does,
/// for functions of text that copy digits, or leave them out.
pub fn decimal_goes_through(
    p: &mut Prover,
    copy: impl Fn(&Term) -> Term,
    skip: &[&dyn Fn(&Term) -> Term],
) {
    let zero = lit("00001100", &E);
    let text = and(&V0, &one(TEXT, &digits(&V1)));
    let number = |t: &Term| app(&text, &app(&and(&not(&V0), &zero), t));
    p.prove_rule(&copy(&number(&V2)), &number(&copy(&V2)), &[(0, 1)]);
    for skip in skip {
        p.prove_rule(&skip(&number(&V2)), &skip(&V2), &[(0, 1)]);
    }
}
