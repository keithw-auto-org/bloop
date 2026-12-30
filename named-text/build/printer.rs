//! The generator for the functions that go over a program with a stack of what comes next.
//!
//! `rule` says for each thing on the stack and each bit what `print` writes, and what comes
//! next. People have to read that. The other functions do the same, and only write something
//! else: `lower` copies all bits but those that say if a call has parentheses.
//!
//! Every word is followed by a space. A term's data says how many calls end with it.

use crate::decimal::*;
use crate::define::*;
use crate::helpers::*;
use crate::list::Lists;
use crate::names::{END, Names};
use crate::symbols::{MISTAKE, PRINTER, WIDTH, code, symbol};
use bloop::Term;

struct Rule {
    text: Term,
    next: Term,
}

/// These on the stack, each without data.
fn stack(names: &[&str]) -> String {
    names.iter().map(|name| code(PRINTER, name) + "0").collect()
}

/// Prints `text`. What is on top of the stack becomes `name`, after `first`, and keeps its data.
fn becomes(text: &str, first: &[&str], name: &str) -> Rule {
    Rule { text: lit(&ascii(text), E), next: lit(&(stack(first) + &code(PRINTER, name)), V0) }
}

fn mistake() -> Rule {
    Rule { text: E, next: lit(MISTAKE, E) }
}

struct Printer<'a> {
    names: &'a Names,
    lists: &'a Lists,
    /// A `)` for each 1 at the start of x, and what is after those and the 0 that follows.
    close: u32,
    past: u32,
    /// What is below a stack.
    below: u32,
}

impl Printer<'_> {
    /// Prints `text` at the end of what is on top of the stack, and drops that.
    fn ends(&self, text: &str) -> Rule {
        Rule { text: lit(&ascii(text), one(self.close, V0)), next: one(self.past, V0) }
    }

    /// The start of a command that gives a name, with what comes next. That has nothing but
    /// `Cmd` below it, and then the names that are left.
    fn gives(&self, text: &str, function: bool, next: &[&str]) -> Rule {
        let names = || tails(WIDTH + 2, V0);
        let name = || self.lists.first(names());
        let next = lit(&(stack(next) + &stack(&["Cmd"])), self.lists.rest(names()));
        Rule {
            text: lit(&ascii(text), append(self.names.spell(name()), lit(&ascii(" "), E))),
            next: choose(self.names.is(function, name()), next, lit(MISTAKE, E)),
        }
    }

    /// The end of an index of a function or theorem. If `is_whole`, nothing else is on the stack
    /// for this, and otherwise it has its own data below.
    fn uses(&self, function: bool, has_data: bool, text: &str) -> Rule {
        let numeral = || call(REVAPP, part(V0), E);
        let rest = || if has_data { one(self.past, after(V0)) } else { after(V0) };
        // Below the stack are the names that are left, up to `END`, and then those of all
        // functions and theorems, as a pair.
        let all = || self.names.rest(one(self.below, rest()));
        let list = || if function { part(all()) } else { after(all()) };
        let name = || self.lists.item(numeral(), list());
        Rule {
            text: append(self.names.spell(name()), lit(&ascii(text), E)),
            next: choose(and(one(ACCOK, V0), name()), rest(), lit(MISTAKE, E)),
        }
    }

    /// What the printer does for a bit, by what is on top of its stack.
    fn rule(&self, at: &str, b: bool) -> Rule {
        let digit = if b { "1" } else { "0" };
        let index = |name: &str, first: &str| {
            Rule { text: lit(&ascii(first), E), next: lit(&(code(PRINTER, name) + "0"), V0) }
        };
        let two = |b: bool, one: &str, zero: &str| becomes("", &[], if b { one } else { zero });
        match at {
            // Commands.
            "Cmd" => becomes("", &[if b { "Cmd1" } else { "Cmd0" }], "Cmd"),
            "Cmd0" if !b => self.gives("define ", true, &["Term", "Term", "Term"]),
            "Cmd0" => self.gives("rewrite ", false, &["Fact", "PathS", "How"]),
            "Cmd1" if !b => {
                let next = ["ArgM", "Term", "Term", "Fact", "Fact", "Fact"];
                self.gives("induct ", false, &next)
            }
            "Cmd1" => becomes("qed ", &["Eqn", "Term"], "Term"),
            // A term, and the rest of one after some bits.
            "Term" => two(b, "Term1", "Term0"),
            "Term0" => if b { becomes("", &[], "Bit") } else { self.ends("e ") },
            "Term1" => if b { becomes("", &[], "Paren") } else { index("VarM", "v") },
            "Bit" => becomes(digit, &[], "Rest"),
            "Rest" => two(b, "Rest1", "Rest0"),
            "Rest0" => if b { becomes("", &[], "Bit") } else { self.ends(" ") },
            "Rest1" => if b { becomes("", &[], "RestParen") } else { index("VarM", ".v") },
            // A call. One more call ends with its second argument if this has parentheses.
            "Paren" | "RestParen" => {
                let (text, more) = match (at, b) {
                    ("Paren", true) => ("( ", "1"),
                    (_, true) => (". ( ", "1"),
                    ("Paren", false) => ("", ""),
                    (_, false) => (".", ""),
                };
                let next = stack(&["CallM", "Term"]) + &code(PRINTER, "Term") + more;
                Rule { text: lit(&ascii(text), E), next: lit(&next, V0) }
            }
            // Facts and equations.
            "Fact" => two(b, "Eqn", "Term"),
            "Eqn" if b => index("ThmM", ""),
            "Eqn" => Rule { text: E, next: lit(&(stack(&["EqnM"]) + &code(PRINTER, "Case")), V0) },
            "Case" => if b { becomes("", &[], "Case1") } else { self.ends("@e ") },
            "Case1" => self.ends(&format!("@{digit} ")),
            // Paths, which aren't empty.
            "PathS" => two(b, "PathS1", "PathS0"),
            "PathS0" => if b { becomes("S", &[], "Path") } else { mistake() },
            "PathS1" | "Path1" => becomes(if b { "B" } else { "A" }, &[], "Path"),
            "Path" => two(b, "Path1", "Path0"),
            "Path0" => if b { becomes("S", &[], "Path") } else { self.ends(" ") },
            // The equation of a rewrite, if it has one.
            "How" => if b { self.ends("") } else { becomes("", &[], "Eqn") },
            // An index: whether another bit comes, that bit, and at the end all of it.
            _ if at.ends_with('D') => {
                let more = format!("{}M", &at[..3 + usize::from(at.len() == 5)]);
                Rule { text: E, next: lit(&(code(PRINTER, &more) + "1" + digit), V0) }
            }
            _ if b => {
                let bit = format!("{}D", at.strip_suffix('M').expect("nothing else is left"));
                Rule { text: E, next: lit(&code(PRINTER, &bit), V0) }
            }
            "VarM" => {
                let numeral = call(REVAPP, part(V0), E);
                Rule {
                    text: append(one(DECIMAL, numeral), lit(&ascii(" "), one(self.close, after(V0)))),
                    next: choose(one(ACCOK, V0), one(self.past, after(V0)), lit(MISTAKE, E)),
                }
            }
            "CallM" | "ArgM" => self.uses(true, false, " "),
            "EqnM" => self.uses(true, false, ""),
            "ThmM" => self.uses(false, true, " "),
            _ => unreachable!("{at}"),
        }
    }
}

/// How the functions that only copy bits differ from the printer: they don't look at names.
fn copies(p: &Printer, at: &str, b: bool, has_flags: bool) -> Rule {
    let next = |names: &[&str]| Rule { text: E, next: lit(&(stack(names) + ""), one(p.past, V0)) };
    let mut rule = match at {
        "Cmd0" if !b => next(&["Term", "Term", "Term"]),
        "Cmd0" => next(&["Fact", "PathS", "How"]),
        "Cmd1" if !b => next(&["ArgM", "Term", "Term", "Fact", "Fact", "Fact"]),
        // Without the bit for parentheses, the call comes right away.
        "Term1" | "Rest1" if b && !has_flags => p.rule("Paren", false),
        "VarM" | "ThmM" if !b => Rule { text: E, next: one(p.past, after(V0)) },
        "CallM" | "ArgM" | "EqnM" if !b => Rule { text: E, next: after(V0) },
        _ => p.rule(at, b),
    };
    rule.text = lit(if b { "1" } else { "0" }, E);
    rule
}

/// Adds these functions, and gives the numbers of those that have names.
pub fn generate(
    d: &mut Defs, names: &Names, lists: &Lists,
) -> (u32, Vec<(&'static str, u32)>) {
    let close = d.define_rec(|n| [E, E, lit(&ascii(") "), one(n, V0))]);
    let past = d.define_rec(|n| [E, V0, one(n, V0)]);
    // Only `Cmd` starts with a 1. p has a 1 for each bit that is left of a symbol, and is 0 in
    // its data.
    let below = d.define_rec(|n| {
        let (is_data, is_start) = (|| starts("0", V1), || not(V1));
        let more = |b: &str| {
            let after_data = if b == "0" { E } else { lit("0", E) };
            let left = or(and(starts("1", V1), or(one(TAIL, V1), lit("0", E))), and(is_start(), lit("111111", E)));
            call(n, V0, or(and(is_data(), after_data), and(not(is_data()), left)))
        };
        [E, more("0"), choose(is_start(), tails(WIDTH, V0), more("1"))]
    });
    let p = Printer { names, lists, close, past, below };
    // A table for a rule, and a function that follows it.
    let mut follow = |rule: &dyn Fn(&str, bool) -> Rule, writes: bool, end: Term, other: Term| {
        let row = |key: &str| {
            let at = symbol(PRINTER, &key[1..]);
            at.map_or_else(mistake, |at| rule(at, key.starts_with('1')))
        };
        let next = d.table(1 + WIDTH, mistake().next, |key| row(key).next);
        // At the end, whether this is between commands, and all names are given.
        let is_end = format!("{}{}", stack(&["Cmd"]), END);
        let is_end = d.table(is_end.len(), E, |key| if key == is_end { lit("1", E) } else { E });
        let base = choose(one(is_end, V1), end, other);
        if !writes {
            return d.define_rec(|n| {
                let go = |b| call(n, V0, one(next, lit(b, V1)));
                [base, go("0"), go("1")]
            });
        }
        let say = d.table(1 + WIDTH, E, |key| row(key).text);
        d.define_rec(|n| {
            let go = |b| append(one(say, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
            [base, go("0"), go("1")]
        })
    };
    // print, with a NUL if something is wrong. And whether nothing is.
    let printing = |at: &str, b: bool| p.rule(at, b);
    let run = follow(&printing, true, E, lit(&"0".repeat(8), E));
    let ends = follow(&printing, false, lit("1", E), E);
    // What copies bits. Its state has no names.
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
    let kinds = copy(&|at, b| match (at, b) {
        ("Cmd0", false) => "0",
        ("Cmd0", true) | ("Cmd1", false) => "1",
        _ => "",
    }, false);
    let lower = follow(&|at, b| lower(&p, at, b), true, E, E);
    let plain = follow(&|at, b| plain(&p, at, b), true, E, E);
    let flagged = follow(&|at, b| flagged(&p, at, b), true, E, E);
    let kinds = follow(&|at, b| kinds(&p, at, b), true, E, E);

    // The functions of the layer.
    let with_names = |x: Term| {
        let all = || names.names(x.clone());
        let both = pair(names.of_functions(all()), names.of_theorems(all()));
        lit(&stack(&["Cmd"]), append(all(), lit(END, both)))
    };
    let print = d.unary(|x| call(run, names.rest(x.clone()), with_names(x)));
    let can_print = d.unary(|x| call(ends, names.rest(x.clone()), with_names(x)));
    let start = || lit(&stack(&["Cmd"]), E);
    let lower = d.unary(|x| call(lower, names.rest(x), start()));
    let canonicalize = d.unary(|x| {
        let defaults = names.default(names.kinds(names.names(x.clone())));
        append(defaults, lit(END, call(plain, names.rest(x), start())))
    });
    let lift = d.unary(|x| {
        let defaults = names.default(call(kinds, x.clone(), start()));
        append(defaults, lit(END, call(flagged, x, start())))
    });
    let well_formed = d.unary(|x| {
        let all = || names.names(x.clone());
        let different = |list| one(lists.all_different, list);
        let fine = and(different(names.of_functions(all())), different(names.of_theorems(all())));
        // There has to be an end of the names. If so, something is after it here.
        let has_end = names.rest(append(x.clone(), lit("1", E)));
        and(has_end, and(names.good(all()), and(one(can_print, x.clone()), fine)))
    });
    let functions = vec![
        ("NAMED_RUN", run), ("NAMED_PRINT", print), ("CAN_PRINT", can_print), ("NAMED_LOWER", lower),
        ("NAMED_CANONICALIZE", canonicalize), ("NAMED_LIFT", lift), ("NAMED_WELL_FORMED", well_formed),
    ];
    (below, functions)
}
