//! Generate the entire printer in packed form, its body as text, printed by
//! the printer itself, and the names of the functions in the body.

#[allow(dead_code)]
#[path = "../src/decimal.rs"]
mod decimal;
#[path = "../src/parse.rs"]
mod parse;
mod printer;
#[path = "../src/printer.rs"]
mod run;
#[path = "../src/symbols.rs"]
mod symbols;

use std::{env, fs, path::PathBuf};

fn main() {
    for path in [
        "build", "lib/decimal.bloop", "src/decimal.rs", "src/parse.rs", "src/printer.rs",
        "src/symbols.rs",
    ] {
        println!("cargo::rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let printer = printer::generate();
    let mut definitions = parse::parse(include_str!("../lib/decimal.bloop")).unwrap();
    assert_eq!(definitions.len(), decimal::DECIMAL as usize + 1);
    definitions.extend(printer.definitions.iter().cloned());
    fs::write(out.join("printer.bin"), bloop::pack(&bloop::encode(&definitions))).unwrap();

    // The printer prints its own definitions.
    let (_, print) = printer.functions.iter().find(|(name, _)| *name == "PRINT").unwrap();
    let text = run::Printer::new(definitions, *print).print(&bloop::encode(&printer.definitions));
    assert!(!text.contains(&0), "the printer rejects its own definitions");
    fs::write(out.join("printer.bloop"), text).unwrap();

    let constant = |(name, f): &(&str, u32)| format!("pub const {name}: u32 = {f};\n");
    let constants: String = printer.functions.iter().map(constant).collect();
    let all = format!(
        "/// Every named function of `printer.bloop`, in order.\n\
         pub const PRINTER_FUNCTIONS: &[(&str, u32)] = &{:?};\n",
        printer.functions
    );
    fs::write(out.join("functions.rs"), constants + &all).unwrap();
}
