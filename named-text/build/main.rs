//! Generates the functions of named text as a layer, in packed form, and the numbers of
//! those that have names.
//!
//! They come after those of raw text, and use its helpers, mostly for numbers.

#[path = "../../raw-text/build/define.rs"]
#[allow(dead_code)]
mod define;
mod helpers;
mod list;
mod marks;
mod names;
mod parser;
mod printer;
#[path = "../src/symbols.rs"]
mod symbols;

/// What `define.rs` expects to be there: the helpers of raw text.
mod decimal {
    pub use bloop_raw_text::functions::*;
}

use bloop::{Command, Tail, Term};
use define::Defs;
use std::{env, fs, path::PathBuf};

fn main() {
    for path in ["build", "src/symbols.rs", "../raw-text/build/define.rs"] {
        println!("cargo::rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let mut d = Defs::new();
    d.list = bloop_raw_text::definitions();
    let h = helpers::Helpers::define(&mut d);
    let mut functions = helpers::Helpers::functions();
    let (lists, more) = list::generate(&mut d);
    functions.extend(more);
    let (names, more) = names::generate(&mut d, &h, &lists);
    functions.extend(more);
    let (marks, more) = marks::generate(&mut d, &h, &names, &lists);
    functions.extend(more);
    functions.extend(printer::generate(&mut d, &names, &marks));
    functions.extend(parser::generate(&mut d, &h, &names, &lists, &marks));
    let own = bloop_raw_text::definitions().len();
    // Skipping items of a list is meant to: it's about those calls being remembered.
    let skip = functions.iter().find(|(name, _)| *name == "LIST_SKIP").unwrap().1;
    let others = d.list.iter().enumerate().skip(own).filter(|(n, _)| *n as u32 != skip);
    others.for_each(|(n, command)| calls_itself_once(n as u32, command));
    fs::write(out.join("layer.bin"), bloop::pack(&bloop::encode(&d.list))).unwrap();
    functions.sort_by_key(|(_, f)| *f);
    let numbers = functions.iter().map(|(name, f)| format!("pub const {name}: u32 = {f};\n"));
    let names = format!("\n/// All of these, in order.\npub const NAMED: &[(&str, u32)] = &{functions:?};\n");
    fs::write(out.join("functions.rs"), numbers.collect::<String>() + &names).unwrap();
}

/// Makes sure that a function calls itself at most once in each step. Otherwise, the
/// evaluator can't go over many bits of a string at once.
fn calls_itself_once(n: u32, command: &Command) {
    fn count(n: u32, t: &Term) -> usize {
        match &t.tail {
            Tail::Call(f, a, b) => usize::from(*f == n) + count(n, a) + count(n, b),
            _ => 0,
        }
    }
    let Command::Define(bodies) = command else { return };
    let most = bodies.iter().map(|t| count(n, t)).max();
    assert!(most <= Some(1), "function {n} calls itself more than once: {command:?}");
}
