//! Decimal numbers. The printer turns a numeral into a list of digits, by
//! doubling with carries, and prints them. Here, every digit is shown to be at
//! most nine, the list's value to be the numeral, and reading the printed
//! digits to give the list back.

use crate::prover::*;
use crate::strings::*;
use crate::{AFTER, BYTE, CARRY, DECIMAL, DIGITS, DOUBLE, NONEMPTY, ONES, SUCC, TAIL, TEXT};
use crate::{NUL_FREE, UNPAIR};
use bloop::Term;

/// Functions on digit lists that the proof defines. A digit is that many ones
/// and then a 0, and the first digit is the lowest.
#[derive(Clone, Copy)]
pub struct Numerals {
    /// p is at most nine ones.
    digit: u32,
    /// Every digit of D is one, given that p of the first were already read.
    valid: u32,
    /// The numeral with D's value.
    pub value: u32,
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
        // Twice m, m plus k's length, and ten times m.
        let double = p.define(|_| [E, lit("00", &V0), lit("01", &V0)]);
        let plus = p.define(|f| {
            let next = succ(&call(f, &V0, &V1));
            [V1, next.clone(), next]
        });
        let plus_ten = |t: &Term| call(plus, &lit("1111111111", &E), t);
        let ten = p.define(|f| {
            let twice = one(double, &one(f, &V0));
            [E, twice.clone(), plus_ten(&twice)]
        });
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
        let value = p.define(|f| [E, one(ten, &one(f, &V0)), succ(&one(f, &V0))]);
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
        let base = p.simp(&subst(&r, &[(0, E)])).r;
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
        // One digit, under another condition n.
        let [n, rest] = parts(&V1);
        let [t, data] = parts(&rest);
        let gained = app(&one(s.px, &app(&one(s.rev, &V0), &lit("0", &E))), &data);
        let l = and(&digit, &and(&n, &tagged(&read(&app(&one(BYTE, &V0), &t), &data))));
        let r = and(&digit, &and(&n, &tagged(&read(&t, &gained))));
        let t = p.prove(&l, &r, &[(0, 11)]);
        let t = p.inst(&t, &[(1, s.pair(&V1, &s.pair(&V2, &V3)))]);
        let t = p.simplify(&t);
        p.rule(t);
        // Before any of a digit is read, nothing is gained.
        let [t, data] = parts(&V1);
        let gained = app(&one(s.px, &one(s.rev, &V0)), &data);
        let l = and(&not(&V0), &tagged(&read(&t, &gained)));
        let r = and(&not(&V0), &tagged(&read(&t, &data)));
        if l != r {
            let t = p.prove(&l, &r, &[(0, 1)]);
            let t = p.inst(&t, &[(1, s.pair(&V1, &V2))]);
            let t = p.simplify(&t);
            p.rule(t);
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
        let gained = app(&one(s.px, &app(&one(s.rev, &ones), &V0)), &data);
        let l = and(&valid, &tagged(&read(&text, &data)));
        let r = and(&valid, &tagged(&read(&t, &gained)));
        let t = p.both(f, &V1, &l, &r, &[]);
        // A numeral's.
        let t = p.inst(&t, &[(0, digits(&V0)), (1, make(&E, &V1, &V2))]);
        let t = p.simplify(&t);
        let t = p.unprefix(TAIL, &t);
        p.rule(t);
    }
}

/// Proves that the NUL test says e or 1, and that decimal text passes it.
pub fn nul_free_rules(p: &mut Prover, n: &Numerals) {
    let t = call(NUL_FREE, &V0, &V1);
    p.both_rule(NUL_FREE, &V1, &and(&t, &yes()), &t, &[(1, 8)]);
    n.read_digits(p, |t, _| one(NUL_FREE, t));
}
