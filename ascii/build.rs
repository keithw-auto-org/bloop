//! Generates `printer.bloop`, the second part of the Bloop printer, by
//! running `tools/gen_printer.py`. It is not stored in the repository.

use std::{env, fs, path::Path, process::Command};

fn main() {
    let script = "tools/gen_printer.py";
    println!("cargo::rerun-if-changed={script}");
    let output = Command::new("python3")
        .arg(script)
        .output()
        .expect("generating printer.bloop needs python3");
    assert!(
        output.status.success(),
        "{script} failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("printer.bloop");
    fs::write(out, output.stdout).unwrap();
}
