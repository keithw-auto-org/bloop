//! Generates `printer.bloop`, the second part of the Bloop printer, into
//! the build directory. It is not stored in the repository.

#[path = "../src/print.rs"]
mod print;
mod printer;

use std::{env, fs, path::Path};

fn main() {
    println!("cargo::rerun-if-changed=build");
    println!("cargo::rerun-if-changed=src/print.rs");
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("printer.bloop");
    let text = print::print(&printer::generate()).expect("definitions always have canonical text");
    fs::write(out, text).unwrap();
}
