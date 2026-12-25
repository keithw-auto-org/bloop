//! Generates `printer.bloop`, the second part of the Bloop printer, and the
//! numbers of the functions it defines, into the build directory. Neither is
//! stored in the repository.

#[allow(dead_code)]
#[path = "../src/decimal.rs"]
mod decimal;
#[path = "../src/print.rs"]
mod print;
mod printer;
#[path = "../src/symbols.rs"]
mod symbols;

use std::{env, fs, path::PathBuf};

fn main() {
    for path in ["build", "src/decimal.rs", "src/print.rs", "src/symbols.rs"] {
        println!("cargo::rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let printer = printer::generate();
    let text = print::print(&printer.definitions).expect("definitions always have canonical text");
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
