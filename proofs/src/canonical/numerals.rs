//! Decimal numbers. The printer turns a numeral into a list of digits, by
//! doubling with carries, and prints them. Here, every digit is shown to be at
//! most nine, the list's value to be the numeral, and reading the printed
//! digits to give the list back.

use crate::strings::*;
use bloop::Term;
use bloop_ascii::functions::*;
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
    pub(super) value: u32,
    pub(super) s: Strings,
}

fn succ(t: &Term) -> Term {
    one(SUCC, t)
}

pub(super) fn digits(t: &Term) -> Term {
    one(DIGITS, t)
}

impl Numerals {
    pub fn new(p: &mut Prover, s: Strings) -> Numerals {
        // The parser's functions: twice m, m plus k's length, and ten times m. Also
        // the numeral for a list of digits, all of it. The parser only keeps what
        // an index can have: see `bounded.rs`.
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
