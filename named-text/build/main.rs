//! Generates the functions of named text as a layer, in packed form, and the numbers of
//! those that have names.
//!
//! They come after those of raw text, and use its helpers, mostly for numbers.

#[path = "../../raw-text/build/define.rs"]
#[allow(dead_code)]
mod define;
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
use define::*;
use std::{env, fs, path::PathBuf};

fn main() {
    for path in ["build", "src/symbols.rs", "../raw-text/build/define.rs"] {
        println!("cargo::rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let mut d = Defs::new();
    d.list = bloop_raw_text::definitions();
    let h = names::Helpers::define(&mut d);
    let mut functions = names::generate(&mut d, &h);
    let number = |functions: &[(&str, u32)], name| functions.iter().find(|(n, _)| *n == name).unwrap().1;
    functions.extend(printer::generate(&mut d));
    functions.extend(parser::generate(&mut d, &h));
    let [can_print, good] = ["CAN_PRINT", "GOOD_NAMES"].map(|name| number(&functions, name));
    let well_formed = d.unary(|x| {
        and(call(can_print, x.clone(), E), call(good, x, E))
    });
    functions.push(("NAMED_WELL_FORMED", well_formed));
    let own = bloop_raw_text::definitions().len();
    d.list.iter().enumerate().skip(own).for_each(|(n, command)| calls_itself_once(n as u32, command));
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
