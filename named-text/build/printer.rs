//! The generator for the printer that defines named text. It works like that of raw text:
//! it goes over a program with a stack of what comes next, and `Rule` says for each thing
//! on it and each bit what to print, and what comes instead.
//!
//! Every word is followed by a space.

use crate::decimal::*;
use crate::define::*;
use crate::names::{
    GIVEN_FUNCTION, GIVEN_THEOREM, USED_FUNCTION, USED_THEOREM, after_code, or,
};
use crate::symbols::{MISTAKE, PRINTER, WIDTH, code, symbol};
use bloop::Term;

fn one(f: u32, x: Term) -> Term {
    call(f, x, E)
}

struct Rule {
    text: Term,
    next: Term,
}

fn stack(names: &[&str]) -> String {
    names.iter().map(|name| code(PRINTER, name)).collect()
}

/// Prints `text`, and replaces what is on top of the stack with `names`.
fn say(text: &str, names: &[&str]) -> Rule {
    Rule { text: lit(&ascii(text), E), next: lit(&stack(names), V0) }
}

/// The index of a variable comes, after `text`: this has a 0 for its bits so far.
fn variable(text: &str) -> Rule {
    Rule { text: lit(&ascii(text), E), next: lit(&format!("{}0", stack(&["VarM"])), V0) }
}

fn mistake() -> Rule {
    Rule { text: E, next: lit(MISTAKE, E) }
}

/// What the printer does for a bit, by what is on top of its stack.
fn rule(at: &str, b: bool) -> Rule {
    let digit = if b { "1" } else { "0" };
    // A name starts. Its start has to say that it's the right kind.
    for (kind, start, text, name) in [
        ("GivenF", GIVEN_FUNCTION, "f.", "Name"), ("GivenT", GIVEN_THEOREM, "t.", "Name"),
        ("UsedF", USED_FUNCTION, "f.", "Name"), ("UsedT", USED_THEOREM, "t.", "Name"),
        ("UsedE", USED_FUNCTION, "f.", "NameE"),
    ] {
        let Some(read) = at.strip_prefix(kind) else { continue };
        let read = format!("{read}{digit}");
        return if read == start {
            say(text, &[name])
        } else if start.starts_with(&read) {
            say("", &[&format!("{kind}{read}")])
        } else {
            mistake()
        };
    }
    // The index of a variable: whether another bit comes, that bit, and at the end all of it.
    match at {
        "VarM_" if b => return say("", &["VarD"]),
        "VarD_" => {
            return Rule { text: E, next: lit(&format!("{}1{digit}", stack(&["VarM"])), V0) };
        }
        "VarM_" => {
            let numeral = call(REVAPP, call(UNPAIR, V0, E), E);
            let ok = || one(ACCOK, V0);
            return Rule {
                text: append(one(DECIMAL, numeral), lit(&ascii(" "), E)),
                next: or(and(ok(), after_code(V0)), and(not(ok()), mistake().next)),
            };
        }
        _ => {}
    }
    match at {
        // An item: a bit of the Bloop program comes, or something else.
        "Name" | "NameE" if b => say("", &[&format!("{at}1")]),
        "Name1" | "NameE1" if !b => say("", &[&format!("{at}0")]),
        "Name10" | "NameE10" if b => say("", &[&format!("{at}1")]),
        "Name10" | "NameE10" => say("", &["Char8", &at[..at.len() - 2]]),
        "Name101" if b => say(" ", &[]),
        "NameE101" if b => say("", &[]),
        "Term" if b => say("", &["Open1"]),
        "Open1" if b => say("", &["Open11"]),
        "Open11" if !b => say("( ", &["Bare", "Close"]),
        "Rest" if b => say("", &["RestOpen1"]),
        "RestOpen1" if b => say("", &["RestOpen11"]),
        "RestOpen11" if !b => say(". ( ", &["Bare", "Close"]),
        "Close" if b => say("", &["Close1"]),
        "Close1" if b => say("", &["Close11"]),
        "Close11" if b => say(") ", &[]),
        "Char1" => Rule { text: lit(digit, E), next: V0 },
        _ if at.starts_with("Char") => {
            let left: u8 = at[4..].parse().unwrap();
            Rule { text: lit(digit, E), next: lit(&stack(&[&format!("Char{}", left - 1)]), V0) }
        }
        _ if !at.ends_with('_') => {
            let bit = format!("{at}_");
            if !b && PRINTER.contains(&&*bit) { say("", &[&bit]) } else { mistake() }
        }
        // Commands.
        "Cmd_" => say("", &[if b { "Cmd1" } else { "Cmd0" }]),
        "Cmd0_" if !b => say("define ", &["GivenF", "Term", "Term", "Term", "Cmd"]),
        "Cmd0_" => say("rewrite ", &["GivenT", "Fact", "PathS", "How", "Cmd"]),
        "Cmd1_" if !b => {
            say("induct ", &["GivenT", "UsedF", "Term", "Term", "Fact", "Fact", "Fact", "Cmd"])
        }
        "Cmd1_" => say("qed ", &["Eqn", "Term", "Term", "Cmd"]),
        // A term, and the rest of one after its first bits.
        "Term_" | "Bare_" => say("", &[if b { "Term1" } else { "Term0" }]),
        "Term0_" => if b { say("", &["Bit"]) } else { say("e ", &[]) },
        "Term1_" => if b { say("", &["UsedF", "Term", "Term"]) } else { variable("v") },
        "Bit_" => say(digit, &["Rest"]),
        "Rest_" => say("", &[if b { "Rest1" } else { "Rest0" }]),
        "Rest0_" => if b { say("", &["Bit"]) } else { say(" ", &[]) },
        "Rest1_" => if b { say(".", &["UsedF", "Term", "Term"]) } else { variable(".v") },
        // Facts and equations.
        "Fact_" => say("", &[if b { "Eqn" } else { "Term" }]),
        "Eqn_" => say("", if b { &["UsedT"] } else { &["UsedE", "Case"] }),
        "Case_" => if b { say("", &["Case1"]) } else { say("@e ", &[]) },
        "Case1_" => say(&format!("@{digit} "), &[]),
        // Paths, which aren't empty.
        "PathS_" => say("", &[if b { "PathS1" } else { "PathS0" }]),
        "PathS0_" => if b { say("S", &["Path"]) } else { mistake() },
        "PathS1_" | "Path1_" => say(if b { "B" } else { "A" }, &["Path"]),
        "Path_" => say("", &[if b { "Path1" } else { "Path0" }]),
        "Path0_" => if b { say("S", &["Path"]) } else { say(" ", &[]) },
        // The equation of a rewrite, if it has one.
        "How_" => if b { say("", &[]) } else { say("", &["Eqn"]) },
        _ => mistake(),
    }
}

/// Adds the printer, and gives the numbers of the functions that have names.
pub fn generate(d: &mut Defs) -> Vec<(&'static str, u32)> {
    let row = |key: &str| {
        let at = symbol(PRINTER, &key[1..]);
        at.map_or_else(mistake, |at| rule(at, key.starts_with('1')))
    };
    let say = d.table(1 + WIDTH, E, |key| row(key).text);
    let next = d.table(1 + WIDTH, mistake().next, |key| row(key).next);
    // At the end, a NUL unless this is between commands.
    let end = d.table(WIDTH, lit(&"0".repeat(8), E), |key| {
        if symbol(PRINTER, key) == Some("Cmd") { E } else { lit(&"0".repeat(8), E) }
    });
    let run = d.define_rec(|n| {
        let go = |b| append(one(say, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
        [one(end, V1), go("0"), go("1")]
    });
    let start = || lit(&code(PRINTER, "Cmd"), E);
    let print = d.unary(|x| call(run, x.clone(), start()));
    // Whether it prints a whole program, without a mistake. This goes through the same
    // states.
    let is_end = d.table(WIDTH, E, |key| {
        if symbol(PRINTER, key) == Some("Cmd") { lit("1", E) } else { E }
    });
    let ends = d.define_rec(|n| {
        let go = |b| call(n, V0, one(next, lit(b, V1)));
        [one(is_end, V1), go("0"), go("1")]
    });
    let can_print = d.unary(|x| call(ends, x.clone(), start()));
    vec![
        ("NAMED_SAY", say), ("NAMED_NEXT", next), ("NAMED_RUN", run), ("NAMED_PRINT", print),
        ("CAN_PRINT", can_print),
    ]
}
