//! Exports a proof as a certificate, or checks one.
//!
//! ```text
//! cargo run --release -p bloop-proofs -- export injective.bin
//! cargo run --release -p bloop-proofs -- check injective.bin
//! ```
//!
//! A certificate is an ordinary packed Bloop program, so the `bloop` command
//! checks it too, or any other checker. That says only that its proof is
//! right. `check` also says that it is about the printer in this repository,
//! and that it proves the two theorems in `injective.rs`.
//!
//! `export` writes canonical ASCII instead if the file's name ends in `.bloop`.

use bloop_proofs::injective;
use std::{env, fs, process::ExitCode};

fn run(args: &[String]) -> Result<String, String> {
    let io = |path: &str, e: std::io::Error| format!("{path}: {e}");
    match args {
        [command, path] if command == "export" => {
            let proof = injective::prove();
            let bytes = if path.ends_with(".bloop") {
                bloop_ascii::print(&proof)?.into_bytes()
            } else {
                bloop::pack(&bloop::encode(&proof))
            };
            fs::write(path, &bytes).map_err(|e| io(path, e))?;
            Ok(format!("{path}: {} commands, {} bytes", proof.len(), bytes.len()))
        }
        [command, path] if command == "check" => {
            let certificate = fs::read(path).map_err(|e| io(path, e))?;
            injective::check(&certificate).map_err(|e| format!("{path}: {e}"))?;
            Ok(format!("{path}: printing has an inverse, and the printer is injective"))
        }
        _ => Err("usage: bloop-proofs (export | check) FILE".into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(message) => {
            println!("{message}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
