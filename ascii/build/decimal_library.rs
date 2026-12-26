//! The generator for the first part of the printer: a binary numeral in
//! decimal. `lib/decimal.md` explains it.

use crate::decimal::*;
use crate::define::*;
use bloop::Term;

/// Adds the functions that `src/decimal.rs` numbers, in that order.
pub fn generate(d: &mut Defs) {
    let one = |f: u32, x: Term| call(f, x, E);
    let ones = |n: usize| lit(&"1".repeat(n), E);

    // Strings: x without its first bit, x + 1 for a numeral, x and then p, p if
    // x is nonempty, 1 if x is empty, and 1 if it isn't.
    let add = |name: u32, f: u32| assert_eq!(name, f, "a function out of order");
    add(TAIL, d.define(E, V0, V0));
    add(SUCC, d.define(lit("1", E), lit("1", V0), lit("0", one(SUCC, V0))));
    let then = |b| lit(b, call(APPEND, V0, V1));
    add(APPEND, d.define(V1, then("0"), then("1")));
    add(AND, d.define(E, V1, V1));
    add(NOT, d.define(lit("1", E), E, E));
    add(NONEMPTY, d.define(E, lit("1", E), lit("1", E)));
    // p without as many bits as x has.
    let drop = || call(DROP, V0, one(TAIL, V1));
    add(DROP, d.define(V1, drop(), drop()));

    // A digit is that many ones. For twice a digit, plus a carry, x: whether
    // it's at least ten, what digit is left, and the next carry, as one bit.
    add(GE10, d.unary(|x| one(NONEMPTY, call(DROP, ones(9), x))));
    let if_ge10 = |x: Term, yes: Term, no: Term| {
        let ge10 = one(GE10, x);
        and_or(ge10, yes, no)
    };
    add(ONES, d.unary(|x| if_ge10(x.clone(), call(DROP, ones(10), x.clone()), x)));
    add(CARRY, d.unary(|x| if_ge10(x, lit("1", E), lit("0", E))));

    // Double a list of digits, lowest first, each with a 0 after it. p is the
    // carry, and then two ones for each one of this digit so far.
    add(TOTAL, d.define(E, V0, lit("1", V0)));
    add(FINISH, d.define(E, E, lit("10", E)));
    let total = || one(TOTAL, V1);
    add(DOUBLE, d.define(
        one(FINISH, V1),
        append(append(one(ONES, total()), lit("0", E)), call(DOUBLE, V0, one(CARRY, total()))),
        call(DOUBLE, V0, append(V1, lit("11", E))),
    ));
    let digits = |b| call(DOUBLE, one(DIGITS, V0), lit(b, E));
    add(DIGITS, d.define(E, digits("0"), digits("1")));

    // The ASCII character for a digit, and the text for a list of them, whose
    // first digit so far is p.
    let byte = || one(SUCC, one(BYTE, V0));
    add(BYTE, d.define(lit(&ascii("0"), E), byte(), byte()));
    add(TEXT, d.define(
        E,
        append(one(TEXT, V0), one(BYTE, V1)),
        call(TEXT, V0, lit("1", V1)),
    ));
    // Zero has no digits in that list.
    add(DECIMAL, d.unary(|x| {
        let digits = one(DIGITS, x);
        and_or(one(NONEMPTY, digits.clone()), one(TEXT, digits), lit(&ascii("0"), E))
    }));
}
