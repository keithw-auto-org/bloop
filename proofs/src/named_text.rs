//! That named text is a layer. This isn't finished: it has the equations that are proved so far.

use crate::strings::{Strings, and, app, not, tagged};
use bloop::{Command, Term};
use bloop_named_text::functions::*;
use bloop_prove::*;
use bloop_raw_text::functions::{EQUAL, SUCC, TAIL, UNPAIR};

/// What comes after the last name, and the place of a function that goes over names, at the
/// start of one.
const END: &str = "01";
const START: &str = "00000";
/// The stack at the start of a program.
const CMD: &str = "10000000";

pub fn prove() -> Vec<Command> {
    let definitions = bloop_named_text::definitions();
    let mut p = Prover::new(definitions.clone());
    let strings = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    lowering(&mut p, strings);
    lifting(&mut p, strings);
    p.finish(definitions.len()).program
}

fn after_names(x: &Term) -> Term {
    call(NAMES_AFTER_END, x, &lit(START, &E))
}

/// lower (canonicalize P) = lower P.
fn lowering(p: &mut Prover, strings: Strings) {
    // After a mistake, nothing comes any more.
    let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
    for f in [COPY_LOWER, COPY_PLAIN, COPY_FLAGGED, COPY_KINDS] {
        p.both_rule(nothing, &E, &call(f, &V0, &lit("0000000", &E)), &E, &[]);
    }
    let copied = |x: &Term, q: &Term| call(COPY_PLAIN, x, q);
    let l = call(COPY_LOWER, &copied(&V0, &V1), &V1);
    let t = p.induct(COPY_LOWER, &V1, &l, &[(1, 7)]);
    p.rule_back(&t);

    // Any string that was put into groups leaves one at the start of a group. v1 says how much
    // was left of one before, by its first 3 bits, and then has what follows.
    let states = |p: &mut Prover, f: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (0..8).map(|n| (format!("{n:03b}"), f(n % 7))).collect();
        p.table(&rows, &subst(&f(0), &[(0, E)]))
    };
    let left = states(p, &|n| lit(&"1".repeat(n), &E));
    let place = states(p, &|n| lit(&format!("{:05b}", (8 - n) % 8), &E));
    let next = states(p, &|n| lit(&format!("{:03b}", (n + 6) % 7), &V0));
    let follows = states(p, &|_| V0);
    let after = |x: &Term, place: &Term| call(NAMES_AFTER_END, x, place);
    let f = p.define(|f| {
        let more = call(f, &V0, &one(next, &V1));
        [after_names(&one(follows, &V1)), more.clone(), more]
    });
    let grouped = app(&call(NAMES_GROUPED, &V0, &one(left, &V1)), &one(follows, &V1));
    let skipped = after_names(&one(follows, &V1));
    let t = p.both(f, &V1, &after(&grouped, &one(place, &V1)), &skipped, &[(1, 3)]);
    let t = p.inst(&t, &[(1, lit("000", &V2))]);
    let t = p.simplify(&t);
    p.rule(t);

    // So all default names are skipped. v1 has how many functions and theorems there were so
    // far, and then what follows.
    let pair = |a: &Term, b: &Term| strings.pair(a, b);
    let skip = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(skip, &V1, &one(AFTER_CODE, &pair(&V0, &V1)), &V1, &[]);
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let (functions, theorems, rest) = (part(&V1), part(&after(&V1)), after(&after(&V1)));
    let f = p.define(|f| {
        let more = |a: &Term, b: &Term| call(f, &V0, &pair(a, &pair(b, &rest)));
        let next = |x: &Term| one(SUCC, x);
        [after_names(&rest), more(&next(&functions), &theorems), more(&functions, &next(&theorems))]
    });
    let counts = pair(&functions, &pair(&theorems, &E));
    let names = app(&call(NAMES_DEFAULT, &V0, &counts), &rest);
    let t = p.both(f, &V1, &after_names(&names), &after_names(&rest), &[]);
    // At the start, there are none of either.
    let t = p.inst(&t, &[(1, lit("00", &V2))]);
    let t = p.simplify(&t);
    p.rule(t);

    // The equation. First, what these two do for any string, whatever it starts with.
    let any = &[(0, 1)];
    let start = lit(CMD, &E);
    p.prove_rule(&one(NAMED_LOWER, &V0), &call(COPY_LOWER, &after_names(&V0), &start), any);
    let kinds = call(NAMES_KINDS, &call(NAMES_BEFORE_END, &V0, &lit(START, &E)), &lit(START, &E));
    let defaults = call(NAMES_DEFAULT, &kinds, &lit("00", &E));
    let program = call(COPY_PLAIN, &after_names(&V0), &start);
    p.prove_rule(&one(NAMED_CANONICALIZE, &V0), &app(&defaults, &lit(END, &program)), any);
    let lower = |x: &Term| one(NAMED_LOWER, x);
    let t = p.prove(&lower(&one(NAMED_CANONICALIZE, &V0)), &lower(&V0), &[]);
    p.qed(&t);
}

/// canonicalize P = lift (lower P), if P is well-formed.
fn lifting(p: &mut Prover, strings: Strings) {
    // `lift` follows a program without the bits for parentheses. Its stack is the same as that
    // of the other functions, except right before such a bit: then it's past that already.
    let code = |name: &str| bloop_named_text::symbols::code(bloop_named_text::symbols::PRINTER, name);
    let parens = [code("Paren"), code("RestParen")];
    let call_of = |v: &Term| {
        let next = format!("{}0{}0{}", code("CallM"), code("Term"), code("Term"));
        lit(&next, v)
    };
    let rows = |f: &dyn Fn(&str, bool) -> Term| -> Vec<(String, Term)> {
        (0..128).map(|n| format!("{n:07b}")).map(|key| {
            let t = f(&key, parens.contains(&key));
            (key, t)
        }).collect()
    };
    let past = p.table(&rows(&|key, is| if is { call_of(&V0) } else { lit(key, &V0) }), &E);
    let pad = p.table(&rows(&|_, is| if is { lit("0", &E) } else { E }), &E);
    let past = |q: &Term| one(past, q);
    let below = one(NOT_PAREN, &V0);
    p.prove_rule(&past(&below), &below, &[(0, 7)]);
    p.prove_rule(&one(pad, &below), &E, &[(0, 7)]);

    // The kinds of its commands are the same with and without those bits.
    let lowered = call(COPY_LOWER, &V0, &V1);
    let t = p.induct(COPY_COMMANDS, &V1, &call(COPY_KINDS, &lowered, &past(&V1)), &[(1, 7)]);
    let at_start = p.inst(&t, &[(1, lit(CMD, &E))]);
    let at_start = p.simplify(&at_start);
    p.rule_back(&at_start);
    p.rule_back(&t);

    // The bits for parentheses as 0, or left out and put in again as 0: that's the same if the
    // program ends properly. Right before such a bit, `lift` has put it in already.
    let ends = call(COPY_ENDS, &V0, &V1);
    let f = p.define(|f| {
        let step = |b: &str| {
            let out = call(COPY_PLAIN_SAY, &lit(b, &V1), &E);
            call(strings.then, &call(f, &V0, &call(COPY_PLAIN_NEXT, &lit(b, &V1), &E)), &out)
        };
        [and(&call(COPY_ENDS, &E, &V1), &tagged(&E)), step("0"), step("1")]
    });
    let l = and(&ends, &tagged(&app(&one(pad, &V1), &call(COPY_FLAGGED, &lowered, &past(&V1)))));
    let r = and(&ends, &tagged(&call(COPY_PLAIN, &V0, &V1)));
    let t = p.both(f, &V1, &l, &r, &[(1, 8)]);
    let t = p.inst(&t, &[(1, lit(CMD, &E))]);
    let t = p.simplify(&t);
    // Without the tags, and for the second part of a program.
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let t = p.within(&one(TAIL, &HOLE), &t);
    let t = p.simplify(&t);
    let same_program = p.inst(&t, &[(0, after_names(&V0))]);
    let start = lit(CMD, &E);
    let (program, at_start) = (after_names(&V0), |f: u32, x: &Term| call(f, x, &start));

    // What it is to be well-formed. The first two parts are what is used here.
    let names = call(NAMES_BEFORE_END, &V0, &lit(START, &E));
    let kinds = call(NAMES_KINDS, &names, &lit(START, &E));
    let commands = at_start(COPY_COMMANDS, &program);
    let (ends, fit) = (at_start(COPY_ENDS, &program), call(EQUAL, &kinds, &commands));
    let bloop = one(bloop_raw_text::LAYER.well_formed, &one(NAMED_LOWER, &V0));
    let whole = {
        let different = |f: u32| one(LIST_ALL_DIFFERENT, &one(f, &names));
        let has_end = after_names(&app(&V0, &lit("1", &E)));
        let good = call(NAMES_GOOD, &names, &lit("00", &E));
        let different = and(&different(NAMES_OF_FUNCTIONS), &different(NAMES_OF_THEOREMS));
        and(&has_end, &and(&good, &and(&one(CAN_PRINT, &V0), &different)))
    };
    let (others, whole) = (whole.clone(), and(&bloop, &whole));
    let when = |t: &Term| and(&ends, &and(&fit, &and(&whole, t)));
    let well_formed = one(NAMED_WELL_FORMED, &V0);
    p.prove_rule(&well_formed, &and(&ends, &and(&fit, &whole)), &[(0, 1)]);

    // Both sides are default names for some kinds, and then a program.
    let named = |kinds: &Term, program: &Term| {
        app(&call(NAMES_DEFAULT, kinds, &lit("00", &E)), &lit(END, program))
    };
    let lifted = |x: &Term| named(&at_start(COPY_KINDS, x), &at_start(COPY_FLAGGED, x));
    p.prove_rule(&one(NAMED_LIFT, &V0), &lifted(&V0), &[(0, 1)]);
    let (plain, flagged) = (at_start(COPY_PLAIN, &program), same_flagged(&at_start(COPY_LOWER, &program), &start));
    let l = and(&well_formed, &one(NAMED_CANONICALIZE, &V0));
    let r = and(&well_formed, &one(NAMED_LIFT, &one(NAMED_LOWER, &V0)));
    let from = p.prove(&l, &when(&named(&kinds, &plain)), &[]);
    // First the programs, and then the kinds, which are equal if `fit`.
    let same_program = p.sym(&same_program);
    let inside = and(&fit, &and(&whole, &named(&kinds, &HOLE)));
    let t = inside_if(p, &ends, &plain, &flagged, &same_program, &inside);
    let t = p.trans(&from, &t);
    let same_kinds = p.replace();
    let same_kinds = p.inst(&same_kinds, &[(0, kinds.clone()), (1, commands.clone())]);
    let inside = and(&whole, &named(&HOLE, &flagged));
    let step = inside_if(p, &fit, &kinds, &commands, &same_kinds, &inside);
    let step = p.within(&and(&ends, &HOLE), &step);
    let t = p.trans(&t, &step);
    let to = p.prove(&r, &when(&named(&commands, &flagged)), &[]);
    let to = p.sym(&to);
    let t = p.trans(&t, &to);
    p.qed(&t);

    // well_formed (lower P) for Bloop, if P is well-formed. That's one of the things it checks.
    let yes = |t: &Term| and(t, &tagged(&E));
    // That it's among them is enough, wherever it is.
    let [a, b, c, d] = [5, 6, 7, 8].map(Term::var);
    let all = |t: &Term| and(&a, &and(&b, &and(&c, &and(&d, t))));
    let t = p.prove(&all(&yes(&c)), &all(&tagged(&E)), &[(7, 1)]);
    let t = p.inst(&t, &[(5, ends.clone()), (6, fit.clone()), (7, bloop.clone()), (8, others.clone())]);
    let from = p.prove(&and(&well_formed, &yes(&bloop)), &t.l, &[]);
    let to = p.prove(&and(&well_formed, &tagged(&E)), &t.r, &[]);
    let to = p.sym(&to);
    let t = p.trans(&from, &t);
    let t = p.trans(&t, &to);
    p.qed(&t);
}

fn same_flagged(lowered: &Term, start: &Term) -> Term {
    call(COPY_FLAGGED, lowered, start)
}

/// If `and c a = and c b`, a can be replaced by b anywhere after an `and c`: this gives
/// `and c t[a] = and c t[b]`, where t has a hole.
fn inside_if(p: &mut Prover, c: &Term, a: &Term, b: &Term, same: &Thm, t: &Term) -> Thm {
    let or = |a: &Term, b: &Term| call(OR, a, b);
    let fill = |x: &Term| subst(t, &[(9, x.clone())]);
    // a is b if c, and otherwise a.
    let either = p.prove(&or(&and(&V0, &V1), &and(&not(&V0), &V1)), &V1, &[(0, 1)]);
    let split = p.inst(&either, &[(0, c.clone()), (1, a.clone())]);
    let split = p.sym(&split);
    let same = p.within(&or(&HOLE, &and(&not(c), a)), same);
    let replaced = p.trans(&split, &same);
    let replaced = p.within(&and(c, t), &replaced);
    // Then it only matters whether c is empty.
    let (vc, va, vb) = (Term::var(7), Term::var(8), Term::var(6));
    let l = and(&vc, &fill(&or(&and(&vc, &vb), &and(&not(&vc), &va))));
    let chosen = p.prove(&l, &and(&vc, &fill(&vb)), &[(7, 1)]);
    let chosen = p.inst(&chosen, &[(7, c.clone()), (8, a.clone()), (6, b.clone())]);
    p.trans(&replaced, &chosen)
}
