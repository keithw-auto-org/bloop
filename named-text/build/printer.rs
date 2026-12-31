//! The generator for the functions that go over a program with a stack of what comes next.
//!
//! `print` does it in two passes. The first one writes the program with marks where a name or
//! number goes, and the second one, in `marks.rs`, puts those in.
//!
//! `rule` says for each thing on the stack and each bit what the first pass writes, and what
//! comes next. People have to read that. The other functions do the same, and only write
//! something else: `lower` copies all bits but those that say if a call has parentheses.
//!
//! Every word is followed by a space. A term's data says how many calls end with it.

use crate::decimal::*;
use crate::define::*;
use crate::helpers::*;
use crate::marks::Marks;
use crate::names::{END, Names};
use bloop_raw_text::LAYER as RAW_TEXT;
use crate::symbols::marks::{BIT_0, BIT_1, CALL, END as END_MARK, EQUATION, GIVEN, NUMBER, THEOREM};
use crate::symbols::{MISTAKE, PRINTER, WIDTH, code, symbol};
use bloop::Term;

/// Bloop's own function for whether something is a program.
const BLOOP_WELL_FORMED: u32 = RAW_TEXT.well_formed;

struct Rule {
    text: Term,
    next: Term,
}

/// These on the stack, each without data.
fn stack(names: &[&str]) -> String {
    names.iter().map(|name| code(PRINTER, name) + "0").collect()
}

/// Writes `text`. What is on top of the stack becomes `name`, after `first`, and keeps its data.
fn becomes(text: &[u8], first: &[&str], name: &str) -> Rule {
    Rule { text: lit(&bytes(text), E), next: lit(&(stack(first) + &code(PRINTER, name)), V0) }
}

fn mistake() -> Rule {
    Rule { text: E, next: lit(MISTAKE, E) }
}

struct Printer {
    /// A `)` for each 1 at the start of x, and what is after those and the 0 that follows.
    close: u32,
    past: u32,
    /// A stack if what is on top can wait there, and otherwise a mistake.
    waiting: u32,
    /// The same for between commands.
    command: u32,
    /// What is below something, if no call ends with that.
    no_data: u32,
    /// `Eqn` instead of something, if no call ends with that.
    equation: u32,
}

/// What can wait on the stack until what is above it ends.
const WAITING: [&str; 6] = ["Cmd", "Term", "Fact", "Eqn", "PathS", "How"];

impl Printer {
    /// Drops what is on top of the stack. What was below it is on top now. That can only be
    /// something that waits, and the proof is easier if that is clear here.
    fn drop(&self) -> Term {
        one(self.waiting, one(self.past, V0))
    }

    /// Writes `text` at the end of what is on top of the stack, and drops that.
    fn ends(&self, text: &[u8]) -> Rule {
        Rule { text: lit(&bytes(text), one(self.close, V0)), next: self.drop() }
    }

    /// What the printer does for a bit, by what is on top of its stack.
    fn rule(&self, at: &str, b: bool) -> Rule {
        let digit = if b { b"1" } else { b"0" };
        let two = |b: bool, one: &str, zero: &str| becomes(b"", &[], if b { one } else { zero });
        match at {
            // Commands.
            "Cmd" => two(b, "Cmd1", "Cmd0"),
            "Cmd0" if !b => becomes(&[b"define ", &[GIVEN][..], b" "].concat(), &["Term", "Term", "Term"], "Cmd"),
            "Cmd0" => becomes(&[b"rewrite ", &[GIVEN][..], b" "].concat(), &["Fact", "PathS", "How"], "Cmd"),
            "Cmd1" if !b => {
                let next = ["CallM", "Term", "Term", "Fact", "Fact", "Fact"];
                becomes(&[b"induct ", &[GIVEN][..], b" ", &[CALL]].concat(), &next, "Cmd")
            }
            "Cmd1" => becomes(b"qed ", &["Eqn", "Term", "Term"], "Cmd"),
            // A term, and the rest of one after some bits.
            "Term" => two(b, "Term1", "Term0"),
            "Term0" => if b { becomes(b"", &[], "Bit") } else { self.ends(b"e ") },
            "Term1" => if b { becomes(b"", &[], "Paren") } else { becomes(&[b'v', NUMBER], &[], "VarM") },
            "Bit" | "RestBit" => becomes(digit, &[], "Rest"),
            "Rest" => two(b, "Rest1", "Rest0"),
            "Rest0" => if b { becomes(b"", &[], "RestBit") } else { self.ends(b" ") },
            "Rest1" => {
                if b { becomes(b"", &[], "RestParen") } else { becomes(&[b'.', b'v', NUMBER], &[], "VarM") }
            }
            // A call. One more call ends with its second argument if this has parentheses.
            "Paren" | "RestParen" => {
                let (text, more): (&[u8], _) = match (at, b) {
                    ("Paren", true) => (b"( ", "1"),
                    (_, true) => (b". ( ", "1"),
                    ("Paren", false) => (b"", ""),
                    (_, false) => (b".", ""),
                };
                let index = if (at, b) == ("RestParen", false) { "RestCallM" } else { "CallM" };
                let next = stack(&[index, "Term"]) + &code(PRINTER, "Term") + more;
                Rule { text: lit(&bytes(&[text, &[CALL]].concat()), E), next: lit(&next, V0) }
            }
            // Facts and equations.
            "Fact" => two(b, "Eqn", "Term"),
            "Eqn" => {
                if b { becomes(&[THEOREM], &[], "ThmM") } else { becomes(&[EQUATION], &[], "EqnM") }
            }
            "Case" => if b { becomes(b"", &[], "Case1") } else { self.ends(b"e ") },
            "Case1" => self.ends(&[&digit[..], b" "].concat()),
            // Paths, which aren't empty.
            "PathS" => two(b, "PathS1", "PathS0"),
            "PathS0" => if b { becomes(b"S", &[], "Path") } else { mistake() },
            "PathS1" | "Path1" => becomes(if b { b"B" } else { b"A" }, &[], "Path"),
            "Path" => two(b, "Path1", "Path0"),
            "Path0" => if b { becomes(b"S", &[], "Path") } else { self.ends(b" ") },
            // The equation of a rewrite, if it has one.
            "How" => {
                if b {
                    // Only another command can come after this, and no call ends with it.
                    Rule { text: E, next: one(self.command, one(self.no_data, V0)) }
                } else {
                    Rule { text: E, next: one(self.equation, V0) }
                }
            }
            // An index: whether another bit comes, that bit, and the end of it.
            _ => {
                let (what, is_bit) = (&at[..at.len() - 1], at.ends_with('D'));
                match (is_bit, b) {
                    (true, _) => becomes(&[if b { BIT_1 } else { BIT_0 }], &[], &format!("{what}M")),
                    (false, true) => becomes(b"", &[], &format!("{what}D")),
                    // The case comes right after the name of a function whose equation is meant.
                    (false, false) if what == "Eqn" => becomes(&[END_MARK, b'@'], &[], "Case"),
                    (false, false) => self.ends(&[END_MARK, b' ']),
                }
            }
        }
    }
}

/// What the functions that only copy bits do. They don't have to know how many calls end with a
/// term, or if a call comes right after bits. Without the bit for parentheses, one comes right
/// away.
fn copies(p: &Printer, at: &str, b: bool, has_flags: bool) -> Rule {
    let mut rule = match at {
        "Paren" | "RestParen" => p.rule("Paren", false),
        "Term1" | "Rest1" if b && !has_flags => p.rule("Paren", false),
        _ => p.rule(at, b),
    };
    rule.text = lit(if b { "1" } else { "0" }, E);
    rule
}

/// The marks in what the printer writes at a step, without the text around them.
fn marks_of(p: &Printer, at: &str, b: bool) -> String {
    let at = if at.ends_with("Paren") { "Paren" } else { at };
    let bits: String = p.rule(at, b).text.bits.iter().map(|b| if *b { '1' } else { '0' }).collect();
    let marks = CALL..=END_MARK;
    let bytes_of = |mark: &u8| bytes(&[*mark]);
    let all: Vec<String> = marks.map(|mark| bytes_of(&mark)).collect();
    (0..bits.len() / 8).map(|i| &bits[8 * i..8 * i + 8]).filter(|byte| all.iter().any(|m| m == byte)).collect()
}

/// Adds these functions, and gives the numbers of those that have names.
pub fn generate(
    d: &mut Defs, names: &Names, marks: &Marks,
) -> Vec<(&'static str, u32)> {
    let close = d.define_rec(|n| [E, E, lit(&ascii(") "), one(n, V0))]);
    let past = d.define_rec(|n| [E, V0, one(n, V0)]);
    let waiting = d.table(WIDTH, lit(MISTAKE, E), |key| match symbol(PRINTER, key) {
        Some(at) if WAITING.contains(&at) => lit(key, V0),
        _ => lit(MISTAKE, E),
    });
    let command = d.table(WIDTH, lit(MISTAKE, E), |key| {
        if key == code(PRINTER, "Cmd") { lit(key, V0) } else { lit(MISTAKE, E) }
    });
    let no_data = d.define(E, V0, E);
    let mistake_now = || lit(MISTAKE, E);
    let equation = d.define(mistake_now(), lit(&stack(&["Eqn"]), V0), mistake_now());
    let p = Printer { close, past, waiting, command, no_data, equation };
    // A table for a rule, and a function that follows it.
    let mut tables = Vec::new();
    let mut follow = |rule: &dyn Fn(&str, bool) -> Rule, writes: bool, end: Option<(String, Term, Term)>| {
        let row = |key: &str| {
            let at = symbol(PRINTER, &key[1..]);
            at.map_or_else(mistake, |at| rule(at, key.starts_with('1')))
        };
        let next = d.table(1 + WIDTH, mistake().next, |key| row(key).next);
        // At the end, one of two things, by whether the stack starts like it should.
        let base = end.map_or(E, |(should, yes, no)| {
            let is_end = d.table(should.len(), E, |key| if key == should { lit("1", E) } else { E });
            choose(one(is_end, V1), yes, no)
        });
        if !writes {
            return d.define_rec(|n| {
                let go = |b| call(n, V0, one(next, lit(b, V1)));
                [base, go("0"), go("1")]
            });
        }
        let say = d.table(1 + WIDTH, E, |key| row(key).text);
        tables.push((say, next));
        d.define_rec(|n| {
            let go = |b| append(one(say, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
            [base, go("0"), go("1")]
        })
    };
    // The first pass of `print`.
    let run = follow(&|at, b| p.rule(at, b), true, None);
    // Whether that goes through a whole program.
    let is_whole = || Some((code(PRINTER, "Cmd"), lit("1", E), E));
    let run_ends = follow(&|at, b| p.rule(at, b), false, is_whole());
    // What copies bits.
    let copy = |change: &'static dyn Fn(&str, bool) -> &'static str, has_flags: bool| {
        move |p: &Printer, at: &str, b: bool| {
            let mut rule = copies(p, at, b, has_flags);
            rule.text = lit(change(at, b), E);
            rule
        }
    };
    fn bit(b: bool) -> &'static str {
        if b { "1" } else { "0" }
    }
    let lower = copy(&|at, b| if at.ends_with("Paren") { "" } else { bit(b) }, true);
    let plain = copy(&|at, b| if at.ends_with("Paren") { "0" } else { bit(b) }, true);
    let flagged = copy(&|at, b| if b && ["Term1", "Rest1"].contains(&at) { "10" } else { bit(b) }, false);
    fn kind(at: &str, b: bool) -> &'static str {
        match (at, b) {
            ("Cmd0", false) => "0",
            ("Cmd0", true) | ("Cmd1", false) => "1",
            _ => "",
        }
    }
    let kinds = copy(&kind, false);
    // The same for a program that has the bits for parentheses, and whether one ends properly.
    let commands = copy(&kind, true);
    let copy_lower = follow(&|at, b| lower(&p, at, b), true, None);
    let copy_plain = follow(&|at, b| plain(&p, at, b), true, None);
    let copy_flagged = follow(&|at, b| flagged(&p, at, b), true, None);
    let copy_kinds = follow(&|at, b| kinds(&p, at, b), true, None);
    let copy_commands = follow(&|at, b| commands(&p, at, b), true, None);
    let copy_ends = follow(&|at, b| copies(&p, at, b, true), false, is_whole());
    // Only the marks for names and numbers that the first pass of `print` writes.
    let copy_marks = follow(&|at, b| {
        let mut rule = copies(&p, at, b, true);
        rule.text = lit(&marks_of(&p, at, b), E);
        rule
    }, true, None);

    // The functions of the layer. `print` needs all names, and then those of functions and those
    // of theorems.
    let start = || lit(&stack(&["Cmd"]), E);
    let marked = |x: Term| call(run, names.rest(x), start());
    let lists = |x: Term| {
        let all = || names.names(x.clone());
        let both = pair(names.of_functions(all()), names.of_theorems(all()));
        pair(all(), both)
    };
    let print = d.unary(|x| marks.put_in(marked(x.clone()), lists(x)));
    let lower = d.unary(|x| call(copy_lower, names.rest(x), start()));
    let canonicalize = d.unary(|x| {
        let defaults = names.default(names.kinds(names.names(x.clone())));
        append(defaults, lit(END, call(copy_plain, names.rest(x), start())))
    });
    let lift = d.unary(|x| {
        let defaults = names.default(call(copy_kinds, x.clone(), start()));
        append(defaults, lit(END, call(copy_flagged, x, start())))
    });
    let well_formed = d.unary(|x| {
        let all = || names.names(x.clone());
        let fine = names.lists_are_fine(lists(x.clone()));
        let missing = marks.missing(call(copy_marks, names.rest(x.clone()), start()), lists(x.clone()));
        // There has to be an end of the names. If so, something is after it here.
        let has_end = names.rest(append(x.clone(), lit("1", E)));
        // The program ends properly, its names fit its commands, and it stands for a Bloop
        // program. And the names are fine, and there is one for each number that is used.
        let ends = call(copy_ends, names.rest(x.clone()), start());
        let commands = || call(copy_commands, names.rest(x.clone()), start());
        let fit = call(EQUAL, names.kinds(all()), commands());
        // Writing the names one after the other gives the list.
        let in_order = call(EQUAL, names.in_order(commands(), all()), all());
        let whole = and(has_end, and(in_order, and(names.each_fine(commands(), all()), and(not(missing), fine))));
        let is_bloop = one(BLOOP_WELL_FORMED, one(lower, x.clone()));
        and(ends, and(fit, and(is_bloop, whole)))
    });
    // Those of `copy_plain`: after `run` and `copy_lower`, it's the third one that writes.
    let (plain_say, plain_next) = tables[2];
    let (run_say, run_next) = tables[0];
    let (commands_say, _) = tables[5];
    let functions = vec![
        ("COPY_LOWER", copy_lower), ("COPY_PLAIN", copy_plain), ("COPY_FLAGGED", copy_flagged),
        ("COPY_PLAIN_SAY", plain_say), ("COPY_PLAIN_NEXT", plain_next), ("COPY_KINDS", copy_kinds), ("COPY_COMMANDS", copy_commands),
        ("COPY_COMMANDS_SAY", commands_say), ("COPY_ENDS", copy_ends),
        ("COPY_MARKS", copy_marks),
        ("WAITING", waiting), ("AT_COMMAND", command), ("PAST", past), ("CLOSE", close),
        ("NO_DATA", no_data), ("THEN_EQUATION", equation), ("RUN_SAY", run_say), ("RUN_NEXT", run_next), ("NAMED_RUN", run), ("RUN_ENDS", run_ends), ("NAMED_PRINT", print), ("NAMED_LOWER", lower),
        ("NAMED_CANONICALIZE", canonicalize), ("NAMED_LIFT", lift), ("NAMED_WELL_FORMED", well_formed),
    ];
    functions
}
