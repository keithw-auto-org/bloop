//! Parsing undoes printing, for named text.

use super::marks::{self, Gives, replace, same_conditions};
use crate::strings::{Strings, and, app, inside_if, not, tagged};
use bloop::{Command, Tail, Term};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{PRINTER, WIDTH, code};
use bloop_prove::*;
use bloop_raw_text::functions::{EQUAL, TAIL};

/// The state of a function that goes over names, at the start of one, and what is after those.
const START: &str = "00000";
const END: &str = "01";
/// The stack at the start of a program.
const CMD: &str = "10000000";

pub fn prove() -> Vec<Command> {
    let definitions = bloop_named_text::definitions();
    let mut p = Prover::new(definitions.clone());
    let s = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    equations(&mut p, s).iter().for_each(|t| p.qed(t));
    p.finish(definitions.len()).program
}

/// What `well_formed` says about a program, v0.
pub struct WellFormed {
    /// Each of its parts, in order, and all together.
    pub parts: Vec<Term>,
    pub whole: Thm,
}

impl WellFormed {
    /// Something, if the program is well-formed.
    pub fn when(&self, t: &Term) -> Term {
        self.parts.iter().rfold(t.clone(), |t, part| and(part, &t))
    }

    /// If `and c a = and c b`, where c is about parts of this, a can be replaced by b in a term
    /// with a hole.
    pub fn replace(&self, p: &mut Prover, c: &Term, a: &Term, b: &Term, same: &Thm, t: &Term) -> Thm {
        let parts: Vec<&Term> = self.parts.iter().collect();
        let inside = inside_if(p, OR, c, a, b, same, &self.when(t));
        let fill = |x: &Term| self.when(&subst(t, &[(9, x.clone())]));
        let mut twice = |x: &Term| same_conditions(p, &fill(x), &and(c, &fill(x)), &parts);
        let (from, to) = (twice(a), twice(b));
        let to = p.sym(&to);
        let t = p.trans(&from, &inside);
        p.trans(&t, &to)
    }
}

/// A fact under some conditions, without the tag that it has.
fn untagged(p: &mut Prover, t: &Thm) -> Thm {
    let t = p.within(&one(TAIL, &HOLE), t);
    p.simplify(&t)
}

/// A program is its names, the mark after them, and the rest, if that mark is there.
fn has_two_parts(p: &mut Prover, s: Strings) -> Thm {
    // The places in a group of 8 bits, as `names.rs` numbers them. After the first bit of what
    // may be that mark, a 0 hasn't come out yet.
    let ids: Vec<String> = (0..15).map(|n| format!("{n:05b}")).collect();
    let rows = |f: &dyn Fn(usize) -> Term| -> Vec<_> {
        ids.iter().enumerate().map(|(n, id)| (id.clone(), f(n))).collect()
    };
    let place = p.table(&rows(&|n| lit(&ids[n], &E)), &lit(START, &E));
    let held = p.table(&rows(&|n| if n == 8 { lit("0", &E) } else { E }), &E);
    let next = |b: usize, n: usize| match (n, b) {
        (0, 1) => Some(1),
        (0, _) => Some(8),
        (8, 1) => None,
        (7 | 14, _) => Some(0),
        _ => Some(n + 1),
    };
    let (place, held) = (one(place, &V1), one(held, &V1));
    let before = |x: &Term, at: &Term| call(NAMES_BEFORE_END, x, at);
    let after = |x: &Term, at: &Term| call(NAMES_AFTER_END, x, at);
    let steps = [0, 1].map(|b| {
        let to = |n: usize| next(b, n).map_or(E, |n| lit(&ids[n], &E));
        let to = p.table(&rows(&to), &lit(&ids[[8, 1][b]], &E));
        let out = |n: usize| match (n, b) {
            (0, 0) => E,
            (8, 0) => lit("00", &E),
            _ => lit(["0", "1"][b], &E),
        };
        let out = p.table(&rows(&out), &if b == 0 { E } else { lit("1", &E) });
        (one(to, &V1), one(out, &V1))
    });
    let f = p.define(|f| {
        let step = |b: usize| {
            let (to, out) = &steps[b];
            let more = call(s.then, &call(f, &V0, to), out);
            // After the mark, this is all.
            let whole = tagged(&app(&held, &lit(["0", "1"][b], &V0)));
            call(OR, &and(to, &more), &and(&not(to), &whole))
        };
        [E, step(0), step(1)]
    });
    p.prove_rule(&and(&app(&V0, &lit("1", &E)), &V1), &V1, &[(0, 1)]);
    let is_there = after(&app(&V0, &lit("1", &E)), &place);
    let parts = app(&before(&V0, &place), &lit(END, &after(&V0, &place)));
    let when = |t: &Term| and(&is_there, &tagged(t));
    let t = p.both(f, &V1, &when(&parts), &when(&app(&held, &V0)), &[(1, 5)]);
    let t = p.inst(&t, &[(1, E)]);
    p.simplify(&t)
}

/// The parts of a program, v0, and what is checked about it.
pub struct Program {
    pub names: Term,
    pub rest: Term,
    pub lists: Term,
    /// What `print` writes.
    pub text: Term,
    pub ends: Term,
    pub in_order: Term,
    pub each_fine: Term,
    pub has_end: Term,
    /// The lists are fine, and no name is missing.
    pub fine: [Term; 2],
}

impl Program {
    pub fn new(s: Strings) -> Program {
        let start = lit(CMD, &E);
        let of = |f: u32, x: &Term| call(f, x, &lit(START, &E));
        let (names, rest) = (of(NAMES_BEFORE_END, &V0), of(NAMES_AFTER_END, &V0));
        let kinds = |f: u32| one(f, &names);
        let lists = s.pair(&names, &s.pair(&kinds(NAMES_OF_FUNCTIONS), &kinds(NAMES_OF_THEOREMS)));
        let marked = call(NAMED_RUN, &rest, &start);
        let state = lit("1111111000000", &lists);
        let commands = call(COPY_COMMANDS, &rest, &start);
        let marks = call(COPY_MARKS, &rest, &start);
        Program {
            text: call(MARKS_PUT_IN, &marked, &state),
            ends: call(COPY_ENDS, &rest, &start),
            in_order: call(NAMES_IN_ORDER, &commands, &lit("0", &names)),
            each_fine: call(NAMES_EACH_FINE, &commands, &lit("0", &names)),
            has_end: of(NAMES_AFTER_END, &app(&V0, &lit("1", &E))),
            fine: [one(LISTS_ARE_FINE, &lists), not(&call(MARKS_MISSING, &marks, &state))],
            names, rest, lists,
        }
    }

    pub fn well_formed(&self, p: &mut Prover) -> WellFormed {
        let start = lit(CMD, &E);
        let kinds = call(NAMES_KINDS, &self.names, &lit(START, &E));
        let commands = call(COPY_COMMANDS, &self.rest, &start);
        let bloop = one(bloop_raw_text::LAYER.well_formed, &one(NAMED_LOWER, &V0));
        let [fine, none_missing] = self.fine.clone();
        let parts = vec![
            self.ends.clone(), call(EQUAL, &kinds, &commands), bloop, self.has_end.clone(),
            call(EQUAL, &self.in_order, &self.names), self.each_fine.clone(), none_missing, fine,
        ];
        let (last, first) = parts.split_last().unwrap();
        let all = first.iter().rfold(last.clone(), |t, part| and(part, &t));
        let whole = p.prove(&one(NAMED_WELL_FORMED, &V0), &all, &[(0, 1)]);
        WellFormed { parts, whole }
    }
}

/// Parsing undoes printing, and tokenizing leaves printed text alone.
pub fn equations(p: &mut Prover, s: Strings) -> [Thm; 2] {
    let two_parts = p.with_local_rules(|p| has_two_parts(p, s));
    let gives = marks::commands(p);
    let [same_end, same_commands] = p.with_local_rules(|p| same_way(p, gives));
    let structure = super::structure::theorem(p, s);
    let lists = p.with_local_rules(|p| super::list::theorems(p, s));
    let of_text = [Gives::Marks, Gives::Names, Gives::Text].map(|reads| {
        marks::theorem(p, s, reads, gives, &lists)
    });
    let only_marks = marks::only_marks_matter(p, s);
    let program = Program::new(s);
    let well_formed = program.well_formed(p);
    // From here on, all of these are about the program, and in terms of what is checked.
    p.rule(same_end);
    p.rule(same_commands);
    p.rule(only_marks);
    let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &one(AFTER_CODE, &s.pair(&V0, &V1)), &V1, &[]);
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    let of_text = of_text.map(|t| {
        let t = p.inst(&t, &[(0, program.rest.clone()), (1, program.lists.clone())]);
        let t = p.simplify(&t);
        untagged(p, &t)
    });
    let structure = p.inst(&structure, &[(0, program.rest.clone())]);
    let structure = p.simplify(&structure);
    let structure = untagged(p, &structure);
    let two_parts = untagged(p, &two_parts);
    // What a fact is about, after its conditions, and those as one.
    fn sides(t: &Thm, conditions: usize) -> (Term, Term, Term) {
        fn split(t: &Term, conditions: usize) -> (Vec<Term>, Term) {
            if conditions == 0 {
                return (Vec::new(), t.clone());
            }
            let Tail::Call(_, c, rest) = &t.tail else { unreachable!() };
            let (mut all, last) = split(rest, conditions - 1);
            all.insert(0, c.as_ref().clone());
            (all, last)
        }
        let ((all, l), (_, r)) = (split(&t.l, conditions), split(&t.r, conditions));
        let (last, first) = all.split_last().unwrap();
        (first.iter().rfold(last.clone(), |t, c| and(c, &t)), l, r)
    }
    // The same with those as one.
    let grouped = |p: &mut Prover, t: &Thm, conditions: usize| {
        let (c, l, r) = sides(t, conditions);
        let from = p.prove(&and(&c, &l), &t.l, &[]);
        let to = p.prove(&t.r, &and(&c, &r), &[]);
        let t = p.trans(&from, t);
        (c, l, r, p.trans(&t, &to))
    };
    let [taken_out, given, tokens] = of_text.map(|t| grouped(p, &t, 4));
    let (ends, rest, read, structure) = grouped(p, &structure, 1);
    let structure = p.sym(&structure);
    let (has_end, both, whole, two_parts) = grouped(p, &two_parts, 1);

    // The functions of the layer, for anything.
    p.rule(well_formed.whole.clone());
    let any = &[(0, 1)];
    let start = |state: &str| lit(&format!("11111110{state}"), &E);
    p.prove_rule(&one(NAMED_PRINT, &V0), &program.text, any);
    p.prove_rule(&one(NAMED_TOKENIZE, &V0), &call(NAMED_TOKENS, &V0, &start("00")), any);
    let given_in = call(NAMES_GIVEN, &V0, &start("000"));
    let parsed = {
        let [functions, theorems] = [NAMES_OF_FUNCTIONS, NAMES_OF_THEOREMS].map(|of| {
            one(LIST_TABLE_FOR, &one(of, &given_in))
        });
        let tables = lit("1111111000000", &s.pair(&functions, &theorems));
        let marked = call(MARKS_TAKE_OUT, &V0, &tables);
        app(&given_in, &lit(END, &call(NAMED_READ, &marked, &start(CMD))))
    };
    p.prove_rule(&one(NAMED_PARSE, &V0), &parsed, any);

    let printed = one(NAMED_PRINT, &V0);
    let when = |t: &Term| and(&one(NAMED_WELL_FORMED, &V0), t);
    // A chain of steps, each for a hole in what the last one gave.
    let chain = |p: &mut Prover, from: &Term, to: &Term, steps: &[(&Term, &Term, &Term, &Thm)]| {
        let mut now = p.simp(from).r.as_ref().clone();
        let mut all = p.prove(&when(from), &well_formed.when(&now), &[]);
        for (c, a, b, same) in steps {
            let hole = replace(&now, a, &HOLE);
            assert_ne!(hole, now, "{} isn't in {}", show(a), show(&now));
            let t = well_formed.replace(p, c, a, b, same, &hole);
            all = p.trans(&all, &t);
            now = subst(&hole, &[(9, (*b).clone())]);
        }
        let last = p.prove(&well_formed.when(&now), &when(to), &[]);
        p.trans(&all, &last)
    };
    let same = p.replace();
    let same = p.inst(&same, &[(0, program.in_order.clone()), (1, program.names.clone())]);
    let in_order = call(EQUAL, &program.in_order, &program.names);
    let undone = chain(p, &one(NAMED_PARSE, &printed), &V0, &[
        (&given.0, &given.1, &given.2, &given.3),
        (&in_order, &program.in_order, &program.names, &same),
        (&taken_out.0, &taken_out.1, &taken_out.2, &taken_out.3),
        (&ends, &read, &rest, &structure),
        (&has_end, &both, &whole, &two_parts),
    ]);
    let tokenized = chain(p, &one(NAMED_TOKENIZE, &printed), &printed, &[
        (&tokens.0, &tokens.1, &tokens.2, &tokens.3),
    ]);
    [undone, tokenized]
}

/// The printer's stack as the functions that copy bits have it. They don't know how many calls
/// end with a term, and if a call comes right after some bits.
///
/// This gives a function for that, and adds rules for what happens when something is dropped.
pub fn plain_stack(p: &mut Prover) -> impl Fn(&Term) -> Term + use<> {
    // The state: the first bits of what is on the stack, or in its data. For `How`, that is
    // kept, since the printer sees it as a mistake.
    let mut states: Vec<String> = vec!["leave out".into(), "keep".into()];
    for n in 0..WIDTH {
        states.extend((0..1 << n).map(|i| if n == 0 { String::new() } else { format!("{i:0n$b}") }));
    }
    let id = |state: &str| format!("{:08b}", states.iter().position(|s| s == state).unwrap());
    let [call_m, call_d] = ["CallM", "CallD"].map(|name| code(PRINTER, name));
    let (mut out, mut next) = (Vec::new(), Vec::new());
    for state in &states {
        for b in ["0", "1"] {
            let now = format!("{state}{b}");
            let (say, then) = match (state.as_str(), b) {
                ("leave out", "1") => ("", "leave out"),
                ("keep", "1") => (b, "keep"),
                ("leave out" | "keep", _) => (b, ""),
                // Something only comes out once all of it is known.
                _ if now.len() < WIDTH => ("", now.as_str()),
                _ if now == code(PRINTER, "How") => (now.as_str(), "keep"),
                // The others don't know if a call comes right after bits.
                _ => match PRINTER.iter().find(|name| code(PRINTER, name) == now) {
                    Some(&"RestCallM") => (call_m.as_str(), "leave out"),
                    Some(&"RestCallD") => (call_d.as_str(), "leave out"),
                    _ => (now.as_str(), "leave out"),
                },
            };
            let key = format!("{b}{}", id(state));
            out.push((key.clone(), lit(say, &E)));
            next.push((key, lit(&id(then), &E)));
        }
    }
    let (out, next) = (p.table(&out, &E), p.table(&next, &E));
    let plain = p.define(|f| {
        let step = |b: &str| {
            let key = lit(b, &V1);
            app(&one(out, &key), &call(f, &V0, &one(next, &key)))
        };
        [E, step("0"), step("1")]
    });
    let function = plain;
    let plain = |x: &Term, state: &str| call(function, x, &lit(&id(state), &E));

    // Dropping something is the same with and without that.
    let f = p.define(|f| [E, plain(&V0, ""), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &plain(&one(PAST, &V0), ""), &one(PAST, &plain(&V0, "leave out")), &[]);
    p.prove_rule(&plain(&one(WAITING, &V0), ""), &one(WAITING, &plain(&V0, "")), &[(0, 7)]);
    let command = |x: &Term| one(AT_COMMAND, &one(NO_DATA, x));
    p.prove_rule(&plain(&command(&V0), ""), &command(&plain(&V0, "keep")), &[(0, 8)]);
    let then = |x: &Term| one(THEN_EQUATION, x);
    p.prove_rule(&plain(&then(&V0), ""), &then(&plain(&V0, "keep")), &[(0, 1)]);
    let start = lit(&id(""), &E);
    move |x| call(function, x, &start)
}

/// `print` and the functions that copy bits go through a program in the same way: both end
/// properly, and both see the same commands that give names.
fn same_way(p: &mut Prover, gives: u32) -> [Thm; 2] {
    let plain = plain_stack(p);
    [(RUN_ENDS, COPY_ENDS), (gives, COPY_COMMANDS)].map(|(f, copies)| {
        let t = p.induct(f, &V1, &call(copies, &V0, &plain(&V1)), &[(1, 7)]);
        let start = lit(&format!("{}0", code(PRINTER, "Cmd")), &E);
        let t = p.inst(&t, &[(1, start)]);
        p.simplify(&t)
    })
}
