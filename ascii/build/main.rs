//! Generates the functions of canonical ASCII as a layer: the printer, the parser, and
//! the others, as definitions in packed form. Also the printer's own text, printed by
//! the printer itself, and the numbers of the functions that have names. None of these
//! are stored in the repository.

#[allow(dead_code)]
#[path = "../src/decimal.rs"]
mod decimal;
mod decimal_library;
mod define;
mod parser;
mod printer;
#[path = "../src/run.rs"]
mod run;
#[path = "../src/symbols.rs"]
mod symbols;
mod well_formed;

use define::*;
use std::{env, fs, path::PathBuf};

fn main() {
    for path in ["build", "src/decimal.rs", "src/run.rs", "src/symbols.rs"] {
        println!("cargo::rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let write = |name: &str, bytes: &[u8]| fs::write(out.join(name), bytes).unwrap();

    let mut d = Defs::new();
    decimal_library::generate(&mut d);
    let printer = printer::generate(&mut d);
    let number = |name: &str| printer.iter().find(|(n, _)| *n == name).unwrap().1;
    let end = d.list.len();
    let (parser, states) = parser::generate(&mut d, number);
    let well_formed = well_formed::generate(&mut d, number);
    write("printer.bin", &bloop::pack(&bloop::encode(&d.list[..end])));
    write("layer.bin", &bloop::pack(&bloop::encode(&d.list)));

    // The printer prints its own definitions.
    let mut bloop = bloop::Runner::new(&d.list[..end]).unwrap();
    let text = run::bits_text(&bloop.call(number("ASCII_PRINT"), bloop::encode(&d.list[..end])).unwrap());
    assert!(!text.contains(&0), "the printer rejects its own definitions");
    write("printer.bloop", &text);

    let functions = printer.iter().chain(&parser).chain(&well_formed);
    let functions = functions.map(|(name, f)| format!("pub const {name}: u32 = {f};\n"));
    let states = states.iter().map(|(name, code)| format!("pub const {name}: &str = {code:?};\n"));
    let all = format!(
        "/// Every named function of the printer after those for decimal, in order.\n\
         pub const PRINTER_FUNCTIONS: &[(&str, u32)] = &{printer:?};\n",
    );
    write("functions.rs", (functions.chain(states).collect::<String>() + &all).as_bytes());
}
