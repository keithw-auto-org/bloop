//! Reading the structure of a named program undoes writing it: the first pass of `print`, and
//! the last one of `parse`. In between, names and numbers are marks.
//!
//! For each thing that can be on top of the printer's stack, this says what the parser has on
//! its stack at that point, and which bits the printer has gone over that the parser hasn't put
//! out yet.

use crate::strings::{Strings, and, app, tagged};
use bloop::{Command, Term};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{MISTAKE, PARSER, PRINTER, WIDTH, code};
use bloop_prove::*;

/// What the parser has before its state, at the start of a character.
const FIRST_BIT: &str = "11111110";

/// What the parser has on its stack, and the bits that it's behind, for what the printer has on
/// top. The data of that says how many `)` come after what is on the parser's stack.
const AT: &[(&str, &[&str], &str)] = &[
    ("Cmd", &["Cmd"], ""), ("Cmd0", &["Cmd"], "0"), ("Cmd1", &["Cmd"], "1"),
    ("Term", &["Term"], ""), ("Term0", &["Term"], "0"), ("Term1", &["Term"], "1"),
    ("Bit", &["Term"], "01"), ("Paren", &["Term"], "11"),
    ("Rest", &["Rest"], ""), ("Rest0", &["Rest"], "0"), ("Rest1", &["Rest"], "1"),
    ("RestBit", &["Rest"], "01"), ("RestParen", &["Rest"], "11"),
    ("VarM", &["Bits", "Space"], ""), ("VarD", &["Bits", "Space"], "1"),
    ("CallM", &["Bits", "Space"], ""), ("CallD", &["Bits", "Space"], "1"),
    ("RestCallM", &["Bits", "Space"], ""), ("RestCallD", &["Bits", "Space"], "1"),
    ("EqnM", &["Bits", "Case"], ""), ("EqnD", &["Bits", "Case"], "1"),
    ("ThmM", &["Bits", "Space"], ""), ("ThmD", &["Bits", "Space"], "1"),
    ("Fact", &["Fact"], ""), ("Eqn", &["Eqn"], ""), ("Case", &["Case"], ""), ("Case1", &["Case"], "1"),
    ("PathS", &["Path"], ""), ("PathS0", &["Path"], "0"), ("PathS1", &["Path"], "1"),
    ("Path", &["Path"], ""), ("Path0", &["Path"], "0"), ("Path1", &["Path"], "1"),
    ("How", &["How"], ""),
];

fn stack(names: &[&str]) -> String {
    names.iter().map(|name| code(PARSER, name) + "0").collect()
}

pub fn prove() -> Vec<Command> {
    let definitions = bloop_named_text::definitions();
    let mut p = Prover::new(definitions.clone());
    let s = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    let t = theorem(&mut p, s);
    p.qed(&t);
    p.finish(definitions.len()).program
}

/// For a program that ends properly, reading what is written gives that program.
pub fn theorem(p: &mut Prover, s: Strings) -> Thm {
    p.with_local_rules(|p| structure(p, s))
}

fn structure(p: &mut Prover, s: Strings) -> Thm {
    // The parser's stack for the printer's. v1 is how much was read of something on that: up to
    // 7 bits of what it is, and then its data.
    let sigma = {
        // The state: the bits so far after a 1 for each, and 0 in the data.
        let is_whole = |bits: &str| bits.len() == WIDTH;
        let mut states: Vec<String> = Vec::new();
        for n in 0..WIDTH {
            states.extend((0..1 << n).map(|i| if n == 0 { String::new() } else { format!("{i:0n$b}") }));
        }
        let place = |bits: &str| states.iter().position(|s| s == bits).unwrap() + 1;
        let width = 8;
        let id = |n: usize| format!("{n:0width$b}");
        let mut rows_out = Vec::new();
        let mut rows_next = Vec::new();
        for bits in &states {
            for b in ["0", "1"] {
                let (key, now) = (format!("{b}{}", id(place(bits))), format!("{bits}{b}"));
                let is_end = is_whole(&now);
                let at = AT.iter().find(|(name, ..)| is_end && code(PRINTER, name) == now);
                let out = at.map_or(String::new(), |(_, names, _)| stack(names));
                rows_out.push((key.clone(), lit(&out, &E)));
                rows_next.push((key, lit(&if is_end { id(0) } else { id(place(&now)) }, &E)));
            }
        }
        // In the data: a `)` for each 1, and then the next thing.
        for (b, out, next) in [("0", String::new(), id(1)), ("1", stack(&["Close"]), id(0))] {
            rows_out.push((format!("{b}{}", id(0)), lit(&out, &E)));
            rows_next.push((format!("{b}{}", id(0)), lit(&next, &E)));
        }
        let (out, next) = (p.table(&rows_out, &E), p.table(&rows_next, &E));
        p.define(|f| {
            let step = |b: &str| {
                let key = lit(b, &V1);
                app(&one(out, &key), &call(f, &V0, &one(next, &key)))
            };
            [E, step("0"), step("1")]
        })
    };
    // At the start of something, and in the data of something.
    let whole = |x: &Term| call(sigma, x, &lit("00000001", &E));
    let in_data = |x: &Term| call(sigma, x, &lit("00000000", &E));

    // The same for what is on top. This has the bits that the parser is behind as well.
    let rows = |f: &dyn Fn(&[&str], &str) -> Term| -> Vec<_> {
        AT.iter().map(|(at, names, behind)| (code(PRINTER, at), f(names, behind))).collect()
    };
    let top = p.table(&rows(&|names, _| {
        let (last, first) = names.split_last().unwrap();
        // The last one's 0 comes before the `)` that are for it.
        lit(&format!("{}{}0", stack(first), code(PARSER, last)), &in_data(&V0))
    }), &E);
    let behind = p.table(&rows(&|_, behind| lit(behind, &E)), &E);

    // After a mistake, nothing comes any more, and that isn't a whole program.
    let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
    for f in [NAMED_RUN, RUN_ENDS] {
        p.both_rule(nothing, &E, &call(f, &V0, &lit(MISTAKE, &E)), &E, &[]);
    }
    for f in [NAMED_RUN, RUN_ENDS] {
        p.prove_rule(&call(f, &V0, &E), &E, &[(0, 1)]);
    }
    let read = |text: &Term, stack: &Term| call(NAMED_READ, text, &lit(FIRST_BIT, stack));

    // Reading the `)` at the end of a term.
    let f = p.define(|f| {
        let more = call(f, &V0, &V1);
        [read(&V1, &E), read(&V1, &whole(&V0)), more]
    });
    p.both_rule(f, &V1, &read(&app(&one(CLOSE, &V0), &V1), &in_data(&V0)), &read(&V1, &whole(&one(PAST, &V0))), &[]);
    // Then what waited below is on top.
    for f in [WAITING, AT_COMMAND] {
        let below = one(f, &V1);
        let text = call(NAMED_RUN, &V0, &below);
        p.prove_rule(&one(behind, &below), &E, &[(1, 7)]);
        let when = |t: &Term| and(&call(RUN_ENDS, &V0, &below), &tagged(t));
        let (l, r) = (when(&read(&text, &whole(&V1))), when(&read(&text, &one(top, &below))));
        let t = p.prove(&l, &r, &[(1, 7)]);
        // The same after some bits that the parser puts out before.
        for n in 1..=3usize {
            for bits in (0..1 << n).map(|i| format!("{i:0n$b}")) {
                let t = p.within(&call(s.then, &HOLE, &lit(&bits, &E)), &t);
                let t = p.simplify(&t);
                p.rule(t);
            }
        }
        p.rule(t);
    }
    // What a fact or the equation of a rewrite is only shows with its first character. Until
    // then, the parser is behind.
    let ends = |x: &Term, q: &Term| call(RUN_ENDS, x, q);
    let run = |x: &Term, q: &Term| call(NAMED_RUN, x, q);
    let printer = |at: &str, rest: &Term| lit(&code(PRINTER, at), rest);
    let parser = |at: &str, rest: &Term| lit(&code(PARSER, at), rest);
    // v1 is the data of what is on top and what is below, and v2 what the parser has below.
    for (at, then, bit, splits) in [("Fact", "Term", "0", 3), ("Fact", "Eqn", "1", 1)] {
        let q = printer(then, &V1);
        let when = |t: &Term| and(&ends(&V0, &q), &tagged(t));
        let l = when(&read(&run(&V0, &q), &parser(at, &V2)));
        let r = when(&lit(bit, &read(&run(&V0, &q), &parser(then, &V2))));
        let t = p.prove(&l, &r, &[(0, splits)]);
        p.rule(t);
    }
    // The equation of a rewrite, which has its own state if no call ends there.
    let q = one(THEN_EQUATION, &V1);
    p.prove_rule(&one(behind, &q), &E, &[(1, 1)]);
    let when = |t: &Term| and(&ends(&V0, &q), &tagged(t));
    let l = when(&read(&run(&V0, &q), &parser("How", &lit("0", &in_data(&V1)))));
    let r = when(&lit("0", &read(&run(&V0, &q), &one(top, &q))));
    let t = p.prove(&l, &r, &[(1, 1), (0, 1)]);
    p.rule(t);

    // After a rewrite without an equation, that only shows when the next command starts.
    let q = one(AT_COMMAND, &one(NO_DATA, &V1));
    let when = |t: &Term| and(&ends(&V0, &q), &tagged(t));
    let l = when(&read(&run(&V0, &q), &parser("How", &lit("0", &in_data(&V1)))));
    let r = when(&lit("1", &read(&run(&V0, &q), &one(top, &q))));
    let t = p.prove(&l, &r, &[(1, 8), (0, 2)]);
    p.rule(t);

    // Now the whole: for a program that ends properly, reading what is written gives the
    // program, after the bits that the parser is behind.
    let bits_for = |p: &mut Prover, b: &str, at: &str| -> String {
        // The bits that the parser puts out for this one: those that it was behind and this,
        // without those that it's still behind.
        let behind = |at: &str| AT.iter().find(|(name, ..)| *name == at).unwrap().2;
        let next = p.simp(&one(RUN_NEXT, &lit(b, &lit(&code(PRINTER, at), &V0))));
        let next: String = next.r.bits.iter().take(WIDTH).map(|b| if *b { '1' } else { '0' }).collect();
        let next = PRINTER.iter().find(|name| code(PRINTER, name) == next).map_or("", |name| behind(name));
        let all = format!("{}{b}", behind(at));
        all.strip_suffix(next).unwrap_or(&all).into()
    };
    let mut rows = Vec::new();
    for (at, ..) in AT {
        for b in ["0", "1"] {
            let bits = bits_for(p, b, at);
            rows.push((format!("{b}{}", code(PRINTER, at)), lit(&bits, &E)));
        }
    }
    let given = p.table(&rows, &E);
    let f = p.define(|f| {
        let step = |b: &str| {
            let key = lit(b, &V1);
            call(s.then, &call(f, &V0, &one(RUN_NEXT, &key)), &one(given, &key))
        };
        [and(&ends(&E, &V1), &tagged(&E)), step("0"), step("1")]
    });
    let when = |t: &Term| and(&ends(&V0, &V1), &tagged(t));
    let l = when(&app(&one(behind, &V1), &V0));
    let r = when(&read(&run(&V0, &V1), &one(top, &V1)));
    let t = p.both(f, &V1, &l, &r, &[(1, 7)]);
    let t = p.inst(&t, &[(1, printer("Cmd", &lit("0", &E)))]);
    p.simplify(&t)
}
