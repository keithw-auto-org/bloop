//! Generates `printer.bloop`, the second part of the Bloop printer, into
//! the build directory. It is not stored in the repository.

mod printer;

use std::{env, fs, path::Path};

fn main() {
    println!("cargo::rerun-if-changed=build");
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("printer.bloop");
    fs::write(out, printer::generate()).unwrap();
}
