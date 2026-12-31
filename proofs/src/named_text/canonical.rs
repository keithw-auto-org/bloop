//! The canonical version of a well-formed program is well-formed: its default names pass all
//! that is checked.

use super::marks::{self, replace};
use crate::raw_text::numerals::Numerals;
use super::parsing::Program;
use crate::strings::{Strings, and, app, inside_if, not, tagged, yes};
use bloop::{Command, Tail, Term};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{MISTAKE, PARSER, code, marks as bytes_for};
use bloop_prove::*;
use bloop_raw_text::functions::{BYTE, CODE, DECIMAL, DIGITS, EQUAL, SUCC, TAIL, TEXT, UNPAIR};

/// The first bits of the two kinds of names: 7 bits for an `f` or a `t`.
const F: &str = "0110011";
const T: &str = "0010111";
const END: &str = "01";

pub fn prove() -> Vec<Command> {
    let definitions = bloop_named_text::definitions();
    let mut p = Prover::new(definitions.clone());
    let s = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    let t = equation(&mut p, s);
    p.qed(&t);
    p.finish(definitions.len()).program
}

/// If a program is well-formed, its canonical version is.
pub fn equation(p: &mut Prover, s: Strings) -> Thm {
    let known = p.with_local_rules(|p| super::list::theorems(p, s));
    let counting = p.with_local_rules(|p| super::list::counting(p, s));
    let padded = padded(p);
    let fine = p.with_local_rules(|p| names_are_fine(p, s, padded));
    let numbers = p.with_local_rules(|p| names_give_numbers(p, s, padded));
    lists(p, s, &known, &counting, numbers, &fine, padded)
}

/// A function that goes over a list of names, bit by bit. Its state has the place in a group of
/// 8 bits. This has that for the rest of a name, after its first character, and whether the
/// function copies that.
struct Machine<'a> {
    f: u32,
    at: &'a dyn Fn(usize) -> String,
    copies: bool,
}

/// Adds what a machine does with the rest of a name: any string that was put into groups, and
/// the 8 zeros at the end. After that, it has `then` as its state.
fn passes(p: &mut Prover, m: &Machine, then: &str) {
    // v1 says how much is left of a group by its first 3 bits, and then has what follows.
    let states = |p: &mut Prover, f: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (0..8).map(|n| (format!("{n:03b}"), f(n % 7))).collect();
        let f = p.table(&rows, &subst(&f(0), &[(0, E)]));
        one(f, &V1)
    };
    let left = states(p, &|n| lit(&"1".repeat(n), &E));
    let place = states(p, &|n| lit(&(m.at)((8 - n) % 8), &E));
    let next = states(p, &|n| lit(&format!("{:03b}", (n + 6) % 7), &V0));
    let follows = states(p, &|_| V0);
    let go = |x: &Term, at: &Term| call(m.f, x, at);
    let end = go(&follows, &lit(&(m.at)(0), &E));
    let grouped = call(NAMES_GROUPED, &V0, &left);
    let out = |b: &str| states_out(m.copies, b);
    let [out0, out1] = ["0", "1"].map(|b| {
        states(p, &|n| if n == 0 { out(&format!("1{b}")) } else { out(b) })
    });
    let zeros = states(p, &|n| out(&"0".repeat(n)));
    let f = p.define(|f| {
        let more = |out: &Term| app(out, &call(f, &V0, &next));
        [app(&zeros, &end), more(&out0), more(&out1)]
    });
    let r = if m.copies { app(&grouped, &end) } else { end };
    let t = p.both(f, &V1, &go(&app(&grouped, &follows), &place), &r, &[(1, 3)]);
    let t = p.inst(&t, &[(1, lit("000", &V2))]);
    let t = p.simplify(&t);
    p.rule(t);
    // The end of the name.
    let end = p.simp(&go(&lit("00000000", &V0), &lit(&(m.at)(0), &E)));
    let expected = go(&V0, &lit(then, &E));
    let expected = if m.copies { lit("00000000", &expected) } else { expected };
    assert_eq!(*end.r, *p.simp(&expected).r);
}

fn states_out(copies: bool, bits: &str) -> Term {
    if copies { lit(bits, &E) } else { E }
}

fn lists(
    p: &mut Prover, s: Strings, known: &[Thm], counting: &(u32, Thm), numbers: (u32, Vec<Thm>),
    fine: &[Thm], padded: (u32, u32),
) -> Thm {
    let place = |n: usize| format!("{n:05b}");
    let later = |n: usize, more: &str| format!("{}{more}", place(n));
    let start = |f: u32, state: &str| (f, state.to_string());
    let (before, after) = (start(NAMES_BEFORE_END, "00000"), start(NAMES_AFTER_END, "00000"));
    passes(p, &Machine { f: before.0, at: &place, copies: true }, &before.1);
    passes(p, &Machine { f: after.0, at: &place, copies: false }, &after.1);
    // The functions for the names of one kind, and for the kinds, start in one that is right
    // before them.
    for of in [NAMES_OF_FUNCTIONS, NAMES_OF_THEOREMS] {
        passes(p, &Machine { f: of - 1, at: &|n| later(n, "11"), copies: true }, "0000000");
        passes(p, &Machine { f: of - 1, at: &|n| later(n, "10"), copies: false }, "0000000");
    }
    passes(p, &Machine { f: NAMES_KINDS - 1, at: &|n| later(n, "1"), copies: false }, "000000");
    // How these start, for anything.
    let any = &[(0, 1)];
    let rec = |f: u32, x: &Term, state: &str| call(f, x, &lit(state, &E));
    for of in [NAMES_OF_FUNCTIONS, NAMES_OF_THEOREMS] {
        p.prove_rule(&one(of, &V0), &rec(of - 1, &V0, "0000000"), any);
    }
    p.prove_rule(&rec(NAMES_KINDS, &V0, "00000"), &rec(NAMES_KINDS - 1, &V0, "000000"), any);

    // The default names for a string v0, with a 0 for each function and a 1 for each theorem.
    // v1 has how many of either there were before, and then what follows.
    let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &one(AFTER_CODE, &s.pair(&V0, &V1)), &V1, &[]);
    let (part, rest) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let (functions, theorems, follows) = (part(&V1), part(&rest(&V1)), rest(&rest(&V1)));
    let counts = s.pair(&functions, &s.pair(&theorems, &E));
    let names = call(NAMES_DEFAULT, &V0, &counts);
    let succ = |x: &Term| one(SUCC, x);
    // The next state, after a function or a theorem.
    let next = [
        s.pair(&succ(&functions), &s.pair(&theorems, &follows)),
        s.pair(&functions, &s.pair(&succ(&theorems), &follows)),
    ];
    let name = [name_of(F, &functions), name_of(T, &theorems)];
    // Those of one kind, for each bit of v0, where v1 is the number of the next one.
    let [all_f, all_t] = [F, T].map(|kind| p.define(|f| {
        let more = app(&name_of(kind, &V1), &call(f, &V0, &succ(&V1)));
        [E, more.clone(), more]
    }));
    // A bit for each function, or for each theorem.
    let [each_f, each_t] = [0, 1].map(|kind| p.define(|f| {
        let step = |k: usize| if k == kind { lit("1", &one(f, &V0)) } else { one(f, &V0) };
        [E, step(0), step(1)]
    }));
    let mut all = Vec::new();
    for (f, state, given) in [
        (NAMES_BEFORE_END, "00000", app(&names, &lit(END, &follows))),
        (NAMES_AFTER_END, "00000", app(&names, &lit(END, &follows))),
        (NAMES_KINDS - 1, "000000", names.clone()),
        (NAMES_OF_FUNCTIONS - 1, "0000000", names.clone()),
        (NAMES_OF_THEOREMS - 1, "0000000", names.clone()),
    ] {
        let gives = match f {
            NAMES_BEFORE_END => names.clone(),
            NAMES_AFTER_END => follows.clone(),
            _ if f == NAMES_KINDS - 1 => V0,
            _ if f == NAMES_OF_FUNCTIONS - 1 => call(all_f, &one(each_f, &V0), &functions),
            _ => call(all_t, &one(each_t, &V0), &theorems),
        };
        let out = |k: usize| match f {
            NAMES_BEFORE_END => name[k].clone(),
            NAMES_AFTER_END => E,
            _ if f == NAMES_KINDS - 1 => lit(["0", "1"][k], &E),
            _ if (f == NAMES_OF_FUNCTIONS - 1) == (k == 0) => name[k].clone(),
            _ => E,
        };
        let end = p.simp(&subst(&gives, &[(0, E)])).r.as_ref().clone();
        let g = p.define(|g| {
            let step = |k: usize| app(&out(k), &call(g, &V0, &next[k]));
            [end, step(0), step(1)]
        });
        let t = p.both(g, &V1, &rec(f, &given, state), &gives, &[]);
        // At the start, there were none.
        let t = p.inst(&t, &[(1, lit("00", &V2))]);
        let t = p.simplify(&t);
        all.push(t);
    }
    let names = Names { all: [all_f, all_t], each: [each_f, each_t] };
    let without = walking(p, s, &names, known, padded);
    let all_different = different(p, s, &names, known, counting, numbers, without, padded);
    all.extend(all_different);
    all.extend(all_fine(p, s, &names, fine));
    let has = has_names(p, s, &names, &known[5], without);
    // The lists of a program, and those of its canonical version, from the names of the first.
    let one_of = |f: u32, x: &Term| one(f, x);
    let of_program = |x: &Term| {
        s.pair(x, &s.pair(&one_of(NAMES_OF_FUNCTIONS, x), &one_of(NAMES_OF_THEOREMS, x)))
    };
    let of_canonical = |x: &Term| {
        let kinds = call(NAMES_KINDS, x, &lit("00000", &E));
        let default = call(NAMES_DEFAULT, &kinds, &lit("00", &E));
        let of = |k: usize| call(names.all[k], &one(names.each[k], &kinds), &E);
        s.pair(&default, &s.pair(&of(0), &of(1)))
    };
    let others = marks::OtherLists { from: &of_program, to: &of_canonical, known: &has };
    let none_missing = marks::none_missing(p, s, &others);
    join(p, s, &all, &none_missing)
}

/// A default name as an item of a list: its kind, and its number as text.
fn name_of(kind: &str, number: &Term) -> Term {
    let digits = call(NAMES_SEVENS, &one(DECIMAL, number), &lit("11111111", &E));
    app(&call(NAMES_GROUPED, &lit(kind, &digits), &E), &lit("00000000", &E))
}

/// The functions for the default names of one kind: for each bit of v0, from number v1 on. And
/// those for a bit for each function, or each theorem.
#[allow(dead_code)] // For the next steps.
struct Names {
    all: [u32; 2],
    each: [u32; 2],
}

/// The first item, the rest, and a bit for each item, of a list that starts with a name.
///
/// This gives the function for a list v1 without its first items, as many as v0 has bits.
fn walking(p: &mut Prover, s: Strings, names: &Names, known: &[Thm], padded: (u32, u32)) -> u32 {
    let any = &[(0, 1)];
    let (padded, zeros) = padded;
    // v1 says how much is left of a group, and then has what follows.
    let states = |p: &mut Prover, f: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (0..8).map(|n| (format!("{n:03b}"), f(n % 7))).collect();
        let f = p.table(&rows, &subst(&f(0), &[(0, E)]));
        one(f, &V1)
    };
    let left = states(p, &|n| lit(&"1".repeat(n), &E));
    let next = states(p, &|n| lit(&format!("{:03b}", (n + 6) % 7), &V0));
    let place = states(p, &|n| lit(&format!("0{:03b}", (8 - n) % 8), &E));
    let later = states(p, &|n| lit(&format!("10{:03b}", (8 - n) % 8), &E));
    let follows = states(p, &|_| V0);
    let end = |t: &Term| lit("00000000", t);
    let given = app(&call(NAMES_GROUPED, &V0, &left), &end(&follows));
    let each = |x: &Term, state: &Term| call(LIST_EACH - 1, x, state);
    for (l, r) in [
        (call(LIST_FIRST, &given, &left), call(padded, &V0, &left)),
        (call(LIST_REST, &given, &place), follows.clone()),
        (each(&given, &later), each(&follows, &lit("00000", &E))),
    ] {
        let is_first = matches!(l.tail, Tail::Call(LIST_FIRST, ..));
        let f = p.define(|f| {
            let more = |b: &str| {
                let more = call(f, &V0, &next);
                if is_first { lit(b, &more) } else { more }
            };
            [subst(&r, &[(0, E)]), more("0"), more("1")]
        });
        let t = p.both(f, &V1, &l, &r, &[(1, 3)]);
        let t = p.inst(&t, &[(1, lit("000", &V2))]);
        let t = p.simplify(&t);
        p.rule(t);
    }
    p.prove_rule(&one(LIST_EACH, &V0), &each(&V0, &lit("00000", &E)), any);
    // Putting the first item into groups again gives the same groups.
    let outs = ["0", "1"].map(|b| {
        states(p, &|n| if n == 0 { lit(&format!("1{b}"), &E) } else { lit(b, &E) })
    });
    let f = p.define(|f| {
        let step = |b: usize| app(&outs[b], &call(f, &V0, &next));
        [one(zeros, &left), step(0), step(1)]
    });
    let again = |x: &Term| call(NAMES_GROUPED, x, &left);
    let t = p.both(f, &V1, &again(&call(padded, &V0, &left)), &again(&V0), &[(1, 3)]);
    let t = p.inst(&t, &[(1, E)]);
    let t = p.simplify(&t);
    p.rule(t);
    let _ = names;

    // The list without its first items, as many as v0 has bits. Counting to one number more
    // drops one item more.
    let rest = |x: &Term| call(LIST_REST, x, &lit("0000", &E));
    let first = |x: &Term| one(LIST_FIRST, x);
    let without = p.define(|f| {
        let more = call(f, &V0, &rest(&V1));
        [V1, more.clone(), more]
    });
    let function = without;
    let without = |n: &Term, list: &Term| call(without, n, list);
    let f = p.define(|f| {
        let more = call(f, &V0, &rest(&V1));
        [rest(&V1), more.clone(), more]
    });
    p.both_rule(f, &V1, &without(&V0, &rest(&V1)), &rest(&without(&V0, &V1)), &[]);
    let f = p.define(|f| {
        let more = call(f, &V0, &rest(&V1));
        [first(&V1), more.clone(), more]
    });
    p.both_rule(f, &V1, &call(LIST_NTH, &V0, &V1), &first(&without(&V0, &V1)), &[]);
    let count = |x: &Term| one(COUNT, x);
    let f = p.define(|f| {
        [yes(), lit("1", &one(DOUBLE, &count(&V0))), one(DOUBLE, &call(f, &V0, &V1))]
    });
    p.both_rule(f, &V1, &count(&one(SUCC, &V0)), &lit("1", &count(&V0)), &[]);
    p.rule(known[0].clone());

    // Going through a list by number is going through it from its start. v1 has the next number,
    // and then the list.
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let from = without(&count(&part(&V1)), &after(&V1));
    let more = s.pair(&one(SUCC, &part(&V1)), &after(&V1));
    let as_item = |x: &Term| app(&call(NAMES_GROUPED, x, &E), &lit("00000000", &E));
    let written = p.define(|f| {
        let more = app(&as_item(&first(&V1)), &call(f, &V0, &rest(&V1)));
        [E, more.clone(), more]
    });
    let all_fine = p.define(|f| {
        let more = and(&one(NAMES_FINE, &first(&V1)), &call(f, &V0, &rest(&V1)));
        [yes(), more.clone(), more]
    });
    for (by_number, from_start) in [(NAMES_IN_ORDER, written), (NAMES_EACH_FINE, all_fine)] {
        let f = p.define(|f| {
            let first = first(&from);
            let step = if by_number == NAMES_IN_ORDER {
                app(&as_item(&first), &call(f, &V0, &more))
            } else {
                and(&one(NAMES_FINE, &first), &call(f, &V0, &more))
            };
            [if by_number == NAMES_IN_ORDER { E } else { yes() }, step.clone(), step]
        });
        let l = call(by_number, &V0, &V1);
        let t = p.both(f, &V1, &l, &call(from_start, &V0, &from), &[]);
        let t = p.inst(&t, &[(1, lit("0", &V2))]);
        let t = p.simplify(&t);
        p.rule(t);
    }
    // Writing the default names one after the other gives those.
    let (functions, theorems) = (part(&V1), part(&after(&V1)));
    let succ = |x: &Term| one(SUCC, x);
    let counts = |f: &Term, t: &Term| s.pair(f, &s.pair(t, &E));
    let names_from = call(NAMES_DEFAULT, &V0, &counts(&functions, &theorems));
    let f = p.define(|f| [
        E,
        app(&name_of(F, &functions), &call(f, &V0, &counts(&succ(&functions), &theorems))),
        app(&name_of(T, &theorems), &call(f, &V0, &counts(&functions, &succ(&theorems)))),
    ]);
    let t = p.both(f, &V1, &call(written, &V0, &names_from), &names_from, &[]);
    let t = p.inst(&t, &[(1, lit("00", &E))]);
    let t = p.simplify(&t);
    p.rule(t);
    function
}

/// The functions for the bits of a name as its first item has them, in groups of 7 with zeros
/// at the end, and for those zeros.
fn padded(p: &mut Prover) -> (u32, u32) {
    let zeros = p.define(|f| [E, lit("0", &one(f, &V0)), lit("0", &one(f, &V0))]);
    let padded = p.define(|f| {
        let left = call(OR, &and(&V1, &one(TAIL, &V1)), &and(&not(&V1), &lit("111111", &E)));
        let step = |b: &str| lit(b, &call(f, &V0, &left));
        [one(zeros, &V1), step("0"), step("1")]
    });
    (padded, zeros)
}

/// The default name for a number is allowed, for a function, a theorem, and either.
fn names_are_fine(p: &mut Prover, s: Strings, padded: (u32, u32)) -> Vec<Thm> {
    let n = Numerals::new(p, s);
    let (padded, _) = padded;
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &after(&s.pair(&V0, &V1)), &V1, &[]);
    // The bits for some text, whether all of its characters are allowed, and whether there also
    // are any.
    let bits = |t: &Term| call(padded, &call(NAMES_SEVENS, t, &lit("11111111", &E)), &E);
    let allowed = |t: &Term| call(NAMES_CHARACTERS, &bits(t), &lit("11111110", &E));
    let fine = |t: &Term| and(&bits(t), &allowed(t));
    let digit = |x: &Term| one(n.digit, x);
    let byte = |x: &Term| one(BYTE, x);
    for goal in [&allowed as &dyn Fn(&Term) -> Term, &fine] {
        // Other conditions may come in between.
        for others in [vec![V3], vec![V3, V4]] {
            let when = |t: &Term| {
                and(&digit(&V0), &others.iter().rfold(t.clone(), |t, c| and(c, &t)))
            };
            let l = when(&goal(&app(&byte(&V0), &V1)));
            let t = p.prove(&l, &when(&allowed(&V1)), &[(0, 11)]);
            let t = p.simplify(&t);
            p.rule(t);
        }
    }
    // All digits of a valid list. v1 has the ones of the first one so far, and what comes after
    // its text.
    let text = |ones: &Term, then: &Term| app(&call(TEXT, &V0, ones), then);
    let valid = |ones: &Term| call(n.valid, &V0, ones);
    let (ones, then) = (part(&V1), after(&V1));
    let f = p.define(|f| {
        [
            and(&not(&ones), &allowed(&then)),
            and(&digit(&ones), &call(f, &V0, &s.pair(&E, &app(&byte(&ones), &then)))),
            call(f, &V0, &s.pair(&lit("1", &ones), &then)),
        ]
    });
    let when = |t: &Term| and(&valid(&ones), t);
    let t = p.both(f, &V1, &when(&allowed(&text(&ones, &then))), &when(&allowed(&then)), &[]);
    p.rule(t);
    // With one more digit after those, there is something. v1 has that digit after the ones.
    let (last, then) = (part(&after(&V1)), after(&after(&V1)));
    let f = p.define(|f| {
        let next = s.pair(&E, &s.pair(&ones, &app(&byte(&last), &then)));
        let more = s.pair(&lit("1", &ones), &s.pair(&last, &then));
        let go = |t: &Term| and(&digit(&last), t);
        [
            go(&and(&not(&ones), &allowed(&then))),
            go(&call(f, &V0, &next)),
            call(f, &V0, &more),
        ]
    });
    let when = |t: &Term| and(&digit(&last), &and(&valid(&ones), t));
    let l = when(&fine(&text(&ones, &app(&byte(&last), &then))));
    let t = p.both(f, &V1, &l, &when(&allowed(&then)), &[]);
    let t = p.inst(&t, &[(1, lit("0", &s.pair(&V1, &V2)))]);
    let t = p.simplify(&t);
    p.rule(t);
    // So there is for any list that has a digit.
    p.prove_rule(&and(&V0, &E), &E, &[(0, 1)]);
    let any = n.any;
    let then = after(&V1);
    let f = p.define(|f| {
        let all = and(&digit(&ones), &and(&call(n.valid, &V0, &E), &allowed(&then)));
        [E, all, call(f, &V0, &s.pair(&lit("1", &ones), &then))]
    });
    let when = |t: &Term| and(&valid(&ones), &and(&one(any, &V0), t));
    let t = p.both(f, &V1, &when(&fine(&text(&ones, &then))), &when(&allowed(&then)), &[]);
    let t = p.inst(&t, &[(0, one(DIGITS, &app(&V0, &yes()))), (1, lit("0", &E))]);
    let t = p.simplify(&t);
    p.rule(t);
    let mut all = Vec::new();
    for (kind, fine) in [(F, NAMES_FINE_FUNCTION), (T, NAMES_FINE_THEOREM), (F, NAMES_FINE), (T, NAMES_FINE)] {
        let name = |number: &Term| one(fine, &lit(kind, &bits(&one(DECIMAL, number))));
        // For 0, and for a number that ends in a 1.
        let known = [E, app(&V0, &yes())].map(|number| {
            // This is just 1, but it has the number as well.
            let always = call(OR, &yes(), &number);
            p.prove(&name(&number), &always, &[])
        });
        let t = p.with_local_rules(|p| marks::any_number(p, s, &known));
        let right = p.simp(&t.r);
        all.push(p.trans(&t, &right));
    }
    all
}

/// Reading a default name gives its number, so two different numbers have different names.
///
/// This gives a function for that, and what it gives for both kinds.
fn names_give_numbers(p: &mut Prover, s: Strings, padded: (u32, u32)) -> (u32, Vec<Thm>) {
    let taken_out = marks::number_taken_out(p, s);
    let space: String = (0..8).map(|i| if b' ' >> i & 1 == 1 { '1' } else { '0' }).collect();
    // The text of a name after its first character, and what `parse` does with that: it takes the
    // number out, and reads its bits.
    let (padded, _) = padded;
    let spelled = |bits: &Term| call(NAMES_SPELL, bits, &lit("1", &E));
    let bits = |t: &Term| call(padded, &call(NAMES_SEVENS, t, &lit("11111111", &E)), &E);
    let taken = |t: &Term| call(MARKS_TAKE_OUT, &app(t, &lit(&space, &E)), &lit("1111111010100", &E));
    let stack: String = ["Space", "Bits"].iter().map(|name| code(PARSER, name) + "0").collect();
    let read = |t: &Term| one(UNPAIR, &call(NAMED_READ, t, &lit(&format!("11111110{stack}"), &E)));
    let number = p.define(|_| {
        // After 7 bits for the kind.
        let rest = |x: &Term| (0..6).fold(x.clone(), |x, _| one(TAIL, &x));
        let value = |x: &Term| read(&taken(&spelled(&rest(x))));
        [E, value(&V0), value(&V0)]
    });

    // The text is that of the number.
    let same_text = p.with_local_rules(|p| {
        let n = Numerals::new(p, s);
        let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
        let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
        p.both_rule(f, &V1, &after(&s.pair(&V0, &V1)), &V1, &[]);
        let same = |t: &Term| spelled(&bits(t));
        let digit = |x: &Term| one(n.digit, x);
        let byte = |x: &Term| one(BYTE, x);
        for before in [E, V4] {
            let when = |t: &Term| and(&digit(&V0), &and(&V3, &tagged(&app(&before, t))));
            let (l, r) = (same(&app(&byte(&V0), &V1)), app(&byte(&V0), &same(&V1)));
            let t = p.prove(&when(&l), &when(&r), &[(0, 11)]);
            let t = p.simplify(&t);
            p.rule(t);
        }
        let (ones, then) = (part(&V1), after(&V1));
        let f = p.define(|f| [
            and(&not(&ones), &tagged(&same(&then))),
            and(&digit(&ones), &call(f, &V0, &s.pair(&E, &app(&byte(&ones), &then)))),
            call(f, &V0, &s.pair(&lit("1", &ones), &then)),
        ]);
        let when = |t: &Term| and(&call(n.valid, &V0, &ones), &tagged(t));
        let text = call(TEXT, &V0, &ones);
        let l = when(&same(&app(&text, &then)));
        let t = p.both(f, &V1, &l, &when(&app(&text, &same(&then))), &[]);
        let t = p.inst(&t, &[(0, one(DIGITS, &V0)), (1, lit("0", &E))]);
        let t = p.simplify(&t);
        let t = p.within(&one(TAIL, &HOLE), &t);
        let t = p.simplify(&t);
        p.rule(t);
        // The text of a number is that of its digits, or otherwise a 0.
        let zero: String = (0..8).map(|i| if b'0' >> i & 1 == 1 { '1' } else { '0' }).collect();
        let text = app(&and(&V0, &call(TEXT, &one(DIGITS, &V1), &E)), &and(&not(&V0), &lit(&zero, &E)));
        p.prove_rule(&same(&text), &text, &[(0, 1)]);
        let decimal = one(DECIMAL, &V0);
        p.prove(&same(&decimal), &decimal, &[])
    });
    p.rule(same_text);

    // The marks for a number are read as its bits.
    let marked = |n: &Term, then: &Term| {
        app(&one(MARKS_OF_NUMBER, n), &lit(&byte_bits(&[bytes_for::END, b' ']), then))
    };
    let bits_of = |t: &Term| call(NAMED_READ, t, &lit(&format!("11111110{}0", code(PARSER, "Bits")), &E));
    let f = p.define(|f| {
        let more = |b: &str| lit(b, &call(f, &V0, &V1));
        [lit("0", &E), more("10"), more("11")]
    });
    p.both_rule(f, &V1, &bits_of(&marked(&V0, &E)), &app(&one(CODE, &V0), &lit("0", &E)), &[]);
    let value = p.prove(&read(&lit(&byte_bits(&[bytes_for::NUMBER]), &marked(&V0, &E))), &V0, &[]);
    p.rule(value);

    let plain = one(PLAIN_NUMBER, &V0);
    let taken_out = p.inst(&taken_out, &[(1, E)]);
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let same = p.within(&one(TAIL, &HOLE), &taken_out);
    let same = p.simplify(&same);
    let (Tail::Call(_, _, from), Tail::Call(_, _, to)) = (&same.l.tail, &same.r.tail) else {
        unreachable!()
    };
    let all = [F, T].iter().map(|kind| {
        let name = one(number, &lit(kind, &bits(&one(DECIMAL, &V0))));
        // First what `parse` takes out, and then what it reads.
        let l = p.simp(&name).r.as_ref().clone();
        let inside = replace(&l, from, &HOLE);
        let t = inside_if(p, OR, &plain, from, to, &same, &inside);
        let start = p.prove(&and(&plain, &name), &t.l, &[]);
        let end = p.prove(&t.r, &and(&plain, &V0), &[]);
        let t = p.trans(&start, &t);
        p.trans(&t, &end)
    }).collect();
    (number, all)
}

fn byte_bits(text: &[u8]) -> String {
    text.iter().flat_map(|c| (0..8).map(move |i| if c >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// The default names of one kind are all different.
fn different(
    p: &mut Prover, s: Strings, names: &Names, known: &[Thm], counting: &(u32, Thm),
    numbers: (u32, Vec<Thm>), without: u32, padded: (u32, u32),
) -> Vec<Thm> {
    let (padded, _) = padded;
    let (number, gives) = numbers;
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let succ = |x: &Term| one(SUCC, x);
    let or = |a: &Term, b: &Term| call(OR, a, b);
    let first = |x: &Term| one(LIST_FIRST, x);
    let rest = |x: &Term| call(LIST_REST, x, &lit("0000", &E));
    let plain = |x: &Term| one(PLAIN_NUMBER, x);
    let digits = |n: &Term| call(NAMES_SEVENS, &one(DECIMAL, n), &lit("11111111", &E));
    // v1 plus as many as v0 has bits. And counting on from a number leaves no zeros at its end.
    let (add, counted) = (counting.0, &counting.1);
    let add = |n: &Term, k: &Term| call(add, n, k);
    p.prove_rule(&and(&succ(&V0), &V1), &V1, &[(0, 1)]);
    let f = p.define(|f| [yes(), and(&V0, &and(&plain(&V0), &yes())), call(f, &V0, &V1)]);
    let when = |t: &Term| and(&plain(&V0), t);
    let next_is_plain = p.both(f, &V1, &when(&and(&plain(&succ(&V0)), &yes())), &when(&yes()), &[]);

    let next_plain = inside_if(
        p, OR, &plain(&V0), &and(&plain(&succ(&V0)), &yes()), &yes(), &next_is_plain, &and(&HOLE, &V1),
    );
    let next_plain = p.simplify(&next_plain);

    // The same as ones, for the bits of something, and that this only depends on how many.
    let ones = p.define(|f| [E, lit("1", &one(f, &V0)), lit("1", &one(f, &V0))]);
    let ones = |x: &Term| one(ones, x);
    let count = |x: &Term| one(COUNT, x);
    let (mut dropped, mut same_number, mut found_all) = (Vec::new(), Vec::new(), Vec::new());
    // The search goes through a list from its start. v1 has the number of the next one, the
    // name, and the list from there on.
    let (next, wanted, list) = (part(&V1), part(&after(&V1)), after(&after(&V1)));
    let search = p.define(|f| {
        let is_it = call(EQUAL, &first(&list), &wanted);
        let more = s.pair(&succ(&next), &s.pair(&wanted, &rest(&list)));
        let go = or(&and(&is_it, &lit("1", &next)), &call(f, &V0, &more));
        [E, go.clone(), go]
    });
    let kinds = [(F, names.all[0], &gives[0]), (T, names.all[1], &gives[1])];
    for (kind, all, gives) in kinds {
        let from = |u: &Term, k: &Term| call(all, u, k);
        let name = |n: &Term| call(padded, &lit(kind, &digits(n)), &E);
        // Without its first items, as many as v0 has bits, the list goes on from there.
        // v1 has the number k of the first one, and then how many more there are, u.
        let (k, u) = (part(&V1), after(&V1));
        let f = p.define(|f| {
            let more = call(f, &V0, &s.pair(&succ(&k), &u));
            [from(&u, &k), more.clone(), more]
        });
        let l = call(without, &V0, &from(&app(&V0, &u), &k));
        let t = p.both(f, &V1, &l, &from(&u, &add(&V0, &k)), &[]);
        let t = p.inst(&t, &[(1, lit("0", &V1))]);
        let t = p.simplify(&t);
        dropped.push(t);

        // If two names are the same, so are their numbers. v0 and v1 are those, and v2 is what
        // the search gives otherwise.
        let (a, b) = (name(&V0), name(&V1));
        let equal = call(EQUAL, &a, &b);
        let [of_a, of_b] = [0, 1].map(|v| {
            let t = p.inst(gives, &[(0, [V0, V1][v].clone())]);
            let t = p.simplify(&t);
            // The number that is read, for that name.
            let read = p.simp(&one(number, &[&a, &b][v])).r.as_ref().clone();
            (t, read)
        });
        let otherwise = |x: &Term| tagged(&or(&and(&equal, &lit("1", x)), &V2));
        let of_both = |x: &Term| and(&plain(&V1), &otherwise(x));
        let same = p.sym(&of_a.0);
        let first_step = inside_if(p, OR, &plain(&V0), &V0, &of_a.1, &same, &of_both(&HOLE));
        let same = p.replace();
        // Without the first character, which is the same.
        let [a, b] = [V0, V1].map(|n| call(padded, &digits(&n), &E));
        let same = p.inst(&same, &[(0, a.clone()), (1, b.clone())]);
        let equal = call(EQUAL, &a, &b);
        let numbers = lit("1", &one(number, &lit(kind, &HOLE)));
        let second_step = inside_if(p, OR, &equal, &a, &b, &same, &numbers);
        let whole = and(&plain(&V0), &and(&plain(&V1), &tagged(&or(&HOLE, &V2))));
        let second_step = p.within(&whole, &second_step);
        let same = p.sym(&of_b.0);
        let last = inside_if(p, OR, &plain(&V1), &V1, &of_b.1, &same, &otherwise(&HOLE));
        let last = p.within(&and(&plain(&V0), &HOLE), &last);
        let last = p.sym(&last);
        let between = p.prove(&first_step.r, &second_step.l, &[]);
        let t = p.trans(&first_step, &between);
        let t = p.trans(&t, &second_step);
        let between = p.prove(&t.r, &last.l, &[]);
        let t = p.trans(&t, &between);
        let t = p.trans(&t, &last);
        let t = p.simplify(&t);
        same_number.push(t.clone());

        // Here, v1 has the number of the first one, and then how many there are after the one that
        // is wanted, which is v0 after the first one.
        let (k, u) = (part(&V1), after(&V1));
        let n = add(&V0, &k);
        let here = app(&V0, &lit("1", &u));
        let start = s.pair(&k, &s.pair(&name(&n), &from(&here, &k)));
        let found = call(search, &ones(&here), &start);
        let either = p.define(|_| [E, E, lit("1", &or(&V1, &V0))]);
        let with = |x: &Term, y: &Term| call(either, x, y);
        let t2 = p.prove(&with(&and(&V0, &V1), &V2), &and(&V0, &with(&V1, &V2)), &[(0, 1)]);
        let found = p.with_local_rules(|p| {
            p.rule(t2);
            p.rule(t);
            p.rule(next_plain.clone());
            p.prove_rule(&or(&and(&V0, &lit("1", &V1)), &lit("1", &V1)), &lit("1", &V1), &[(0, 1)]);
            let f = p.define(|f| {
                let equal = call(EQUAL, &name(&k), &name(&n));
                let more = call(f, &V0, &s.pair(&succ(&k), &u));
                // v0 has one bit less here, so the number is counted from the next one.
                let last = add(&V0, &succ(&k));
                let equal = replace(&equal, &n, &last);
                let more = and(&plain(&k), &with(&more, &and(&equal, &lit("1", &last))));
                [and(&plain(&k), &tagged(&lit("1", &k))), more.clone(), more]
            });
            let when = |t: &Term| and(&plain(&k), &and(&plain(&n), &tagged(t)));
            p.both(f, &V1, &when(&found), &when(&lit("1", &n)), &[])
        });
        found_all.push(found);
    }
    // The search by number that the library knows is the same as this one.
    let index = |x: &Term, v1: &Term| call(LIST_INDEX, x, v1);
    let (next, wanted, list) = (part(&V1), part(&after(&V1)), after(&after(&V1)));
    let at = call(without, &count(&next), &list);
    let f = p.define(|f| {
        let is_it = call(EQUAL, &first(&at), &wanted);
        let more = s.pair(&succ(&next), &s.pair(&wanted, &list));
        let go = or(&and(&is_it, &lit("1", &next)), &call(f, &V0, &more));
        [E, go.clone(), go]
    });
    let from_start = call(search, &V0, &s.pair(&next, &s.pair(&wanted, &at)));
    let t = p.both(f, &V1, &index(&V0, &V1), &from_start, &[]);
    let t = p.inst(&t, &[(1, lit("0", &s.pair(&V1, &V2)))]);
    let index_is_search = p.simplify(&t);
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let untagged = |p: &mut Prover, t: &Thm| {
        let t = p.within(&one(TAIL, &HOLE), t);
        p.simplify(&t)
    };
    let counted = untagged(p, counted);
    let mut all = Vec::new();
    for ((kind, all_names, _), (dropped, found)) in kinds.into_iter().zip(dropped.iter().zip(&found_all)) {
        let from = |u: &Term, k: &Term| call(all_names, u, k);
        let name = |n: &Term| call(padded, &lit(kind, &digits(n)), &E);
        // It has as many as it was made for.
        let f = p.define(|f| {
            let more = lit("1", &call(f, &V0, &succ(&V1)));
            [E, more.clone(), more]
        });
        let t = p.both(f, &V1, &one(LIST_EACH, &from(&V0, &V1)), &ones(&V0), &[]);
        let t = p.simplify(&t);
        let each_is = t.clone();

        // A list with number v0, and then more, v1.
        let here = app(&count(&V0), &lit("1", &V1));
        let list = from(&here, &E);
        let item = call(LIST_ITEM, &V0, &list);
        let is_index = p.inst(&known[1], &[(0, item.clone()), (1, list.clone())]);
        let with = [(0, one(LIST_EACH, &list)), (1, item), (2, list.clone())];
        let index_is_search = p.inst(&index_is_search, &with);
        let between = p.with_local_rules(|p| p.prove(&is_index.r, &index_is_search.l, &[]));
        let is_index = p.trans(&is_index, &between);
        let is_index = p.trans(&is_index, &index_is_search);
        // The number that counting gives, and the search for its name.
        let n = add(&count(&V0), &E);
        let search = call(search, &ones(&here), &lit("0", &s.pair(&name(&n), &list)));
        let is_search = p.with_local_rules(|p| {
            for t in [&t, dropped] {
                p.rule(t.clone());
            }
            p.prove(&is_index.r, &search, &[])
        });
        let found = p.inst(found, &[(0, count(&V0)), (1, lit("0", &V1))]);
        let found = untagged(p, &found);
        // So looking it up gives v0: that is what counting to it gives.
        let plain_n = plain(&V0);
        let equal = |x: &Term, n: &Term| call(EQUAL, x, &lit("1", n));
        let start = p.within(&and(&plain_n, &equal(&HOLE, &V0)), &is_index);
        let is_search = p.within(&and(&plain_n, &equal(&HOLE, &V0)), &is_search);
        let between = p.with_local_rules(|p| p.prove(&start.r, &is_search.l, &[]));
        let t = p.trans(&start, &between);
        let start = p.trans(&t, &is_search);
        let to_count = inside_if(p, OR, &plain_n, &n, &V0, &counted, &equal(&search, &HOLE));
        let to_count = p.sym(&to_count);
        let as_well = inside_if(
            p, OR, &plain_n, &n, &V0, &counted, &and(&plain(&HOLE), &equal(&search, &n)),
        );
        let as_well = p.sym(&as_well);
        let Tail::Call(_, _, from_search) = &found.l.tail else { unreachable!() };
        let is_n = inside_if(
            p, OR, &plain(&n), from_search, &lit("1", &n), &found, &equal(&HOLE, &n),
        );
        let is_n = p.within(&and(&plain_n, &HOLE), &is_n);
        let done = inside_if(p, OR, &plain_n, &n, &V0, &counted, &and(&plain(&HOLE), &yes()));
        let mut now = start;
        for t in [&to_count, &as_well, &is_n, &done] {
            let between = p.with_local_rules(|p| p.prove(&now.r, &t.l, &[]));
            now = p.trans(&now, &between);
            now = p.trans(&now, t);
        }
        let end = p.prove(&now.r, &and(&plain_n, &yes()), &[]);
        let now = p.trans(&now, &end);

        // The check tries the numbers from v1 on, one for each bit of v0. The list has those
        // after as many as come before v1.
        let all_different = p.with_local_rules(|p| {
            // The names only depend on how many bits there are.
            let f = p.define(|f| {
                let more = app(&item_of(kind, &V1), &call(f, &V0, &succ(&V1)));
                [E, more.clone(), more]
            });
            let same = p.both(f, &V1, &from(&ones(&V0), &V1), &from(&V0, &V1), &[]);
            // Counting gives ones, so a 1 after them is like a 1 before.
            let f = p.define(|f| {
                let more = lit("1", &call(f, &V0, &V1));
                [lit("1", &V1), more.clone(), more]
            });
            let l = app(&ones(&V0), &lit("1", &V1));
            p.both_rule(f, &V1, &l, &lit("1", &app(&ones(&V0), &V1)), &[]);
            let f = p.define(|f| {
                let more = lit("11", &call(f, &V0, &V1));
                [E, more.clone(), more]
            });
            let twice = one(DOUBLE, &V0);
            p.both_rule(f, &V1, &ones(&twice), &one(DOUBLE, &ones(&V0)), &[]);
            let f = p.define(|f| {
                let more = one(DOUBLE, &call(f, &V0, &V1));
                [E, more.clone(), lit("1", &more)]
            });
            let as_ones = p.both(f, &V1, &ones(&count(&V0)), &count(&V0), &[]);
            let l = app(&count(&V0), &lit("1", &V1));
            let r = lit("1", &app(&count(&V0), &V1));
            let back = p.sym(&as_ones);
            let from_ones = p.within(&app(&HOLE, &lit("1", &V1)), &back);
            let to_ones = p.within(&lit("1", &app(&HOLE, &V1)), &as_ones);
            let between = p.prove(&from_ones.r, &to_ones.l, &[]);
            let t = p.trans(&from_ones, &between);
            let moved = p.trans(&t, &to_ones);
            assert_eq!((&*moved.l, &*moved.r), (&l, &r));
            p.rule(moved);
            p.rule(next_plain.clone());
            // With more conditions after it.
            let Tail::Call(_, _, is_found) = &now.l.tail else { unreachable!() };
            let now = inside_if(p, OR, &plain_n, is_found, &yes(), &now, &and(&HOLE, &V2));
            let now = p.simplify(&now);
            p.rule(now);
            let list = |x: &Term, k: &Term| from(&app(&count(k), &ones(x)), &E);
            let tried = |x: &Term, k: &Term| {
                let list = list(x, k);
                let both = s.pair(&one(LIST_TABLE, &list), &list);
                call(LIST_TRY_FROM, x, &s.pair(k, &both))
            };
            let f = p.define(|f| {
                let more = and(&plain(&V1), &call(f, &V0, &succ(&V1)));
                [and(&plain(&V1), &yes()), more.clone(), more]
            });
            let when = |t: &Term| and(&plain(&V1), t);
            let t = p.both(f, &V1, &when(&tried(&V0, &V1)), &when(&yes()), &[]);
            let t = p.inst(&t, &[(1, E)]);
            // The list for some bits is that for as many ones.
            let f = p.define(|f| {
                let more = lit("1", &call(f, &V0, &V1));
                [E, more.clone(), more]
            });
            p.both_rule(f, &V1, &ones(&ones(&V0)), &ones(&V0), &[]);
            let t = p.inst(&t, &[(0, ones(&V0))]);
            let tried = one(LIST_ALL_DIFFERENT, &V1);
            let checked = s.pair(&one(LIST_TABLE, &V1), &V1);
            let checked = call(LIST_TRY_FROM, &one(LIST_EACH, &V1), &lit("0", &checked));
            let is_tried = p.prove(&tried, &checked, &[(1, 1)]);
            let list = from(&ones(&V0), &E);
            let is_tried = p.inst(&is_tried, &[(1, list.clone())]);
            p.rule(each_is.clone());
            let between = p.prove(&is_tried.r, &t.l, &[]);
            let t2 = p.trans(&is_tried, &between);
            let t = p.trans(&t2, &t);
            let same = p.inst(&same, &[(1, E)]);
            let same = p.within(&one(LIST_ALL_DIFFERENT, &HOLE), &same);
            let same = p.sym(&same);
            let t = p.trans(&same, &t);
            let end = p.prove(&t.r, &yes(), &[]);
            p.trans(&t, &end)
        });
        all.push(all_different);
    }
    let _ = same_number;
    all
}

/// The default name for a number as an item of a list.
fn item_of(kind: &str, number: &Term) -> Term {
    name_of(kind, number)
}

/// All default names are fine: those of functions, those of theorems, and all together.
fn all_fine(p: &mut Prover, s: Strings, names: &Names, fine: &[Thm]) -> Vec<Thm> {
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let succ = |x: &Term| one(SUCC, x);
    let plain = |x: &Term| one(PLAIN_NUMBER, x);
    // One more leaves no zeros at the end either.
    p.prove_rule(&and(&succ(&V0), &V1), &V1, &[(0, 1)]);
    let f = p.define(|f| [yes(), and(&V0, &and(&plain(&V0), &yes())), call(f, &V0, &V1)]);
    let when = |t: &Term| and(&plain(&V0), t);
    let next = p.both(f, &V1, &when(&and(&plain(&succ(&V0)), &yes())), &when(&yes()), &[]);
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let mut all = Vec::new();
    p.with_local_rules(|p| {
        // Each of these for any number, with more conditions after them, and one in between.
        let under = |p: &mut Prover, t: &Thm| {
            let Tail::Call(_, c, x) = &t.l.tail else { unreachable!() };
            for inside in [and(&HOLE, &V1), and(&V2, &and(&HOLE, &V1))] {
                let same = inside_if(p, OR, c, x, &yes(), t, &inside);
                let same = p.simplify(&same);
                // Without its first character, a name is the same for all kinds.
                if same.l != same.r {
                    p.rule(same);
                }
            }
        };
        let twice = |t: &Term| and(&V0, &and(&V1, t));
        p.prove_rule(&twice(&and(&V0, &V2)), &twice(&V2), &[(0, 1)]);
        p.prove_rule(&and(&V0, &and(&V0, &V1)), &and(&V0, &V1), &[(0, 1)]);
        // `next` ends with a 1, which isn't needed.
        let Tail::Call(_, c, x) = &next.l.tail else { unreachable!() };
        for inside in [and(&HOLE, &V1), and(&V2, &and(&HOLE, &V1))] {
            let next = inside_if(p, OR, c, x, &yes(), &next, &inside);
            let next = p.simplify(&next);
            p.rule(next);
        }
        for t in fine {
            let t = p.within(&one(TAIL, &HOLE), t);
            let t = p.simplify(&t);
            under(p, &t);
        }

        // The names of one kind, from number v1 on.
        for (all_of, names) in [(NAMES_ALL_FUNCTIONS, names.all[0]), (NAMES_ALL_THEOREMS, names.all[1])] {
            let from = |u: &Term, k: &Term| call(names, u, k);
            let ones = p.define(|f| {
                let more = lit("1", &call(f, &V0, &succ(&V1)));
                [E, more.clone(), more]
            });
            let ones = |x: &Term, k: &Term| call(ones, x, k);
            let Tail::Call(f, ..) = ones(&V0, &V1).tail else { unreachable!() };
            let each = p.both(f, &V1, &one(LIST_EACH, &from(&V0, &V1)), &ones(&V0, &V1), &[]);
            let each = p.simplify(&each);
            p.rule(each);
            let checked = call(all_of - 1, &ones(&V0, &V1), &from(&V0, &V1));
            let f = p.define(|f| {
                let more = and(&plain(&V1), &call(f, &V0, &succ(&V1)));
                [and(&plain(&V1), &yes()), more.clone(), more]
            });
            let when = |t: &Term| and(&plain(&V1), t);
            let t = p.both(f, &V1, &when(&checked), &when(&yes()), &[]);
            let t = p.inst(&t, &[(1, E)]);
            let t = p.simplify(&t);
            p.rule(t);
            let whole = one(all_of, &V1);
            let checked = call(all_of - 1, &one(LIST_EACH, &V1), &V1);
            let t = p.prove(&whole, &checked, &[(1, 1)]);
            let t = p.inst(&t, &[(1, from(&V0, &E))]);
            let end = p.prove(&t.r, &yes(), &[]);
            all.push(p.trans(&t, &end));
        }

        // And all of them, for a string that says of which kind each is. v1 has the next numbers.
        let (f, t) = (part(&V1), part(&after(&V1)));
        let counts = |f: &Term, t: &Term| s.pair(f, &s.pair(t, &E));
        let default = call(NAMES_DEFAULT, &V0, &counts(&f, &t));
        let checked = p.simp(&call(NAMES_EACH_FINE, &V0, &lit("0", &V2)));
        let checked = subst(&checked.r, &[(2, default)]);
        let step = p.define(|g| {
            let go = |f: &Term, t: &Term| call(g, &V0, &counts(f, t));
            let when = |x: &Term| and(&plain(&f), &and(&plain(&t), x));
            [when(&yes()), when(&go(&succ(&f), &t)), when(&go(&f, &succ(&t)))]
        });
        let when = |x: &Term| and(&plain(&f), &and(&plain(&t), x));
        let whole = p.both(step, &V1, &when(&checked), &when(&yes()), &[]);
        let whole = p.inst(&whole, &[(1, lit("00", &E))]);
        let whole = p.simplify(&whole);
        all.push(whole);
    });
    all
}

/// A list of names has as many of one kind as `kinds` says, whatever the list is.
fn as_many(p: &mut Prover, names: &Names) -> [Thm; 2] {
    // The states of the function for one kind, and those of the others at the same point: the
    // place in a group, if the first character is over, and if this name is kept.
    let ids: Vec<String> = (0..60).map(|n| format!("{:05b}{:02b}", n / 4, n % 4)).collect();
    [(NAMES_OF_FUNCTIONS, 0), (NAMES_OF_THEOREMS, 1)].map(|(of, kind)| {
        let table = |p: &mut Prover, f: &dyn Fn(usize, bool, bool) -> String| {
            // It's only kept once the kind is known.
            let row = |n: usize| lit(&f(n / 4, n % 4 >= 2, n % 4 == 3), &E);
            let rows: Vec<_> = ids.iter().enumerate().map(|(n, id)| (id.clone(), row(n))).collect();
            let f = p.table(&rows, &E);
            one(f, &V1)
        };
        let own = table(p, &|place, later, kept| format!("{place:05b}{}{}", u8::from(later), u8::from(kept)));
        let kinds = table(p, &|place, later, _| format!("{place:05b}{}", u8::from(later)));
        // Where `each` is in what comes out.
        let each = {
            let state = |n: usize| {
                let (place, read) = (n / 4, if n < 32 { n / 4 } else { n / 4 - 7 });
                if n % 4 == 3 { format!("1{}{read:03b}", u8::from(place >= 8)) } else { "00000".into() }
            };
            let rows: Vec<_> = ids.iter().enumerate().map(|(n, id)| (id.clone(), lit(&state(n), &E))).collect();
            // After the end of all names, nothing comes any more, so it's at the start of one.
            let f = p.table(&rows, &lit("00000", &E));
            one(f, &V1)
        };
        let l = call(LIST_EACH - 1, &call(of - 1, &V0, &own), &each);
        let r = one(names.each[kind], &call(NAMES_KINDS - 1, &V0, &kinds));
        // The next state for a bit, and what the count is.
        let next = |place: usize, later: bool, kept: bool, b: usize| -> Option<(usize, bool, bool)> {
            let after = match (place, b) {
                (0, 1) => 1,
                (0, _) => 8,
                (8, 1) => return None,
                (7 | 14, _) => 0,
                _ => place + 1,
            };
            Some(match (place, later) {
                (0, false) if b == 1 => (after, false, false),
                (1, false) => (after, false, false),
                // The third bit says of which kind it is.
                (2, false) => (after, true, b == 1 - kind),
                _ => (after, place != 14, kept && place != 14),
            })
        };
        let steps = [0, 1].map(|b| {
            let to = table(p, &|place, later, kept| {
                next(place, later, kept, b).map_or(String::new(), |(place, later, kept)| {
                    format!("{place:05b}{}{}", u8::from(later), u8::from(kept))
                })
            });
            let counts = table(p, &|place, later, _| {
                if place == 2 && !later && b == 1 - kind { "1".into() } else { String::new() }
            });
            (to, counts)
        });
        let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
        for f in [of - 1, NAMES_KINDS - 1] {
            p.both_rule(nothing, &E, &call(f, &V0, &E), &E, &[]);
        }
        let f = p.define(|f| {
            let step = |b: usize| app(&steps[b].1, &call(f, &V0, &steps[b].0));
            [E, step(0), step(1)]
        });
        let t = p.both(f, &V1, &l, &r, &[(1, 7)]);
        let t = p.inst(&t, &[(1, lit("0000000", &E))]);
        let t = p.simplify(&t);
        t
    })
}

/// If a list of names has a name number n of one kind, then the default list for its kinds has
/// one as well. v0 is n, v1 the list, and v2 some more conditions.
fn has_names(
    p: &mut Prover, s: Strings, names: &Names, bits: &Thm, without: u32,
) -> Vec<Thm> {
    let counts = p.with_local_rules(|p| as_many(p, names));
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let succ = |x: &Term| one(SUCC, x);
    // An item number v0 means that there are at least that many bits, and one more.
    let bits = p.with_local_rules(|p| {
        p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
        let t = p.within(&one(TAIL, &HOLE), bits);
        p.simplify(&t)
    });
    let Tail::Call(_, _, enough) = &bits.r.tail else { unreachable!() };
    let Tail::Call(_, ones, _) = &enough.tail else { unreachable!() };
    let Tail::Call(ones, ..) = ones.tail else { unreachable!() };
    let mut all = Vec::new();
    for ((of, from), count) in [NAMES_OF_FUNCTIONS, NAMES_OF_THEOREMS].into_iter().zip(names.all).zip(&counts) {
        let from = |u: &Term, k: &Term| call(from, u, k);
        // The default list without its first names goes on from there.
        let add = p.define(|f| {
            let more = call(f, &V0, &succ(&V1));
            [V1, more.clone(), more]
        });
        let (k, u) = (part(&V1), after(&V1));
        let f = p.define(|f| {
            let more = call(f, &V0, &s.pair(&succ(&k), &u));
            [from(&u, &k), more.clone(), more]
        });
        let l = call(without, &V0, &from(&app(&one(ones, &V0), &u), &k));
        let t = p.both(f, &V1, &l, &from(&u, &call(add, &V0, &k)), &[]);
        let t = p.inst(&t, &[(1, lit("0", &V1))]);
        let dropped = p.simplify(&t);
        // For item number n of the list, and in terms of its kinds.
        let list = p.simp(&one(of, &V1)).r.as_ref().clone();
        let bits = p.inst(&bits, &[(0, one(COUNT, &V0)), (1, list)]);
        let Tail::Call(_, has_item, _) = &bits.l.tail else { unreachable!() };
        let Tail::Call(_, _, enough) = &bits.r.tail else { unreachable!() };
        let count = p.inst(count, &[(0, V1)]);
        let count = p.sym(&count);
        let start = p.within(&and(has_item, &HOLE), &count);
        let same = p.trans(&start, &bits);
        let item = |bits: &Term| {
            let list = call(without, &one(COUNT, &V0), &from(bits, &E));
            and(&one(LIST_FIRST, &list), &V2)
        };
        let t = inside_if(p, OR, has_item, &count.l, enough, &same, &item(&HOLE));
        let t = p.with_local_rules(|p| {
            p.rule(dropped);
            p.simplify(&t)
        });
        all.push(t);
    }
    all
}

/// The equation: if a program is well-formed, its canonical version is.
fn join(p: &mut Prover, s: Strings, known: &[Thm], none_missing: &Thm) -> Thm {
    let start = lit("10000000", &E);
    // The functions that copy bits don't look at whether a call has parentheses.
    let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
    let copies = [COPY_ENDS, COPY_COMMANDS, COPY_MARKS, COPY_LOWER];
    for f in copies.into_iter().chain([COPY_PLAIN]) {
        p.both_rule(nothing, &E, &call(f, &V0, &lit(MISTAKE, &E)), &E, &[]);
    }
    for f in copies {
        let t = p.induct(f, &V1, &call(f, &call(COPY_PLAIN, &V0, &V1), &V1), &[(1, 7)]);
        let t = p.inst(&t, &[(1, start.clone())]);
        p.rule_back(&t);
    }
    let only_marks = marks::only_marks_matter(p, s);
    let program = Program::new(s);
    let well_formed = program.well_formed(p);

    // What is known about default names, and the functions of the layer for anything.
    known.iter().for_each(|t| p.rule(t.clone()));
    p.prove_rule(&and(&app(&V0, &yes()), &V1), &V1, &[(0, 1)]);
    p.rule(only_marks);
    let none_missing = p.simplify(none_missing);
    let of = |f: u32, x: &Term, state: &str| call(f, x, &lit(state, &E));
    let kinds = of(NAMES_KINDS, &of(NAMES_BEFORE_END, &V0, "00000"), "00000");
    let default = call(NAMES_DEFAULT, &kinds, &lit("00", &E));
    let plain = call(COPY_PLAIN, &of(NAMES_AFTER_END, &V0, "00000"), &start);
    p.prove_rule(&one(NAMED_CANONICALIZE, &V0), &app(&default, &lit(END, &plain)), &[(0, 1)]);
    p.prove_rule(&one(NAMED_LOWER, &V0), &call(COPY_LOWER, &of(NAMES_AFTER_END, &V0, "00000"), &start), &[(0, 1)]);
    // The lists are fine if each of these is.
    let (functions, theorems) = (one(UNPAIR, &one(AFTER_CODE, &V0)), one(AFTER_CODE, &one(AFTER_CODE, &V0)));
    let parts = [
        one(LIST_ALL_DIFFERENT, &functions), one(LIST_ALL_DIFFERENT, &theorems),
        one(NAMES_ALL_FUNCTIONS, &functions), one(NAMES_ALL_THEOREMS, &theorems),
    ];
    let all_parts = parts[..3].iter().rfold(parts[3].clone(), |t, c| and(c, &t));
    p.prove_rule(&one(LISTS_ARE_FINE, &V0), &all_parts, &[(0, 1)]);

    // What is checked for the canonical version, and what is left of that.
    let canonical = one(NAMED_CANONICALIZE, &V0);
    let checked = and(&one(NAMED_WELL_FORMED, &canonical), &yes());
    let of_canonical = p.inst(&well_formed.whole, &[(0, canonical)]);
    let t = p.within(&and(&HOLE, &yes()), &of_canonical);
    let left = p.simp(&t.r);
    let t = p.trans(&t, &left);
    let mut all = p.within(&well_formed.when(&HOLE), &t);
    let mut now = t.r.as_ref().clone();
    let mut step = |p: &mut Prover, c: &Term, a: &Term, b: &Term, same: &Thm| {
        let hole = replace(&now, a, &HOLE);
        assert_ne!(hole, now, "{} isn't in {}", show(a), show(&now));
        let t = well_formed.replace(p, c, a, b, same, &hole);
        all = p.trans(&all, &t);
        let left = p.simp(&subst(&hole, &[(9, b.clone())]));
        let t = p.within(&well_formed.when(&HOLE), &left);
        all = p.trans(&all, &t);
        now = left.r.as_ref().clone();
    };
    // Its commands give names of the kinds that the program has.
    let fit = &well_formed.parts[1];
    let Tail::Call(_, kinds, commands) = &fit.tail else { unreachable!() };
    let same = p.replace();
    let same = p.inst(&same, &[(0, (**kinds).clone()), (1, (**commands).clone())]);
    let same = p.sym(&same);
    step(p, fit, commands, kinds, &same);
    // No name is missing, since none is in the program.
    let none = &well_formed.parts[6];
    let known = p.inst(&none_missing, &[(0, program.rest.clone()), (1, program.names.clone())]);
    let known = p.simplify(&known);
    let Tail::Call(_, _, in_canonical) = &known.l.tail else { unreachable!() };
    let from = p.prove(&and(none, in_canonical), &known.l, &[]);
    let to = p.prove(&known.r, &and(none, &yes()), &[]);
    let same = p.trans(&from, &known);
    let same = p.trans(&same, &to);
    step(p, none, in_canonical, &yes(), &same);

    // What is left is known of the program itself: it ends properly, and stands for a Bloop
    // program.
    let [ends, bloop] = [&well_formed.parts[0], &well_formed.parts[2]];
    let same = p.prove(&well_formed.when(&now), &well_formed.when(&and(ends, &and(bloop, &yes()))), &[]);
    let parts: Vec<&Term> = well_formed.parts.iter().collect();
    let once = marks::same_conditions(p, &same.r, &well_formed.when(&yes()), &parts);
    let t = p.trans(&all, &same);
    let t = p.trans(&t, &once);
    // In the layer's own terms.
    let conditions = p.sym(&well_formed.whole);
    let outside = |p: &mut Prover, t: &Term| {
        let from = p.within(&and(&HOLE, t), &conditions);
        let l = well_formed.when(t);
        let start = p.with_local_rules(|p| p.prove(&l, &from.l, &[]));
        p.trans(&start, &from)
    };
    let from = outside(p, &checked);
    let from = p.sym(&from);
    let to = outside(p, &yes());
    let t = p.trans(&from, &t);
    p.trans(&t, &to)
}
