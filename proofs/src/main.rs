//! Exports a proof as a certificate, or checks one.
//!
//! ```text
//! cargo run --release -p bloop-proofs -- export canonical.bin
//! cargo run --release -p bloop-proofs -- check canonical.bin
//! ```
//!
//! A certificate is an ordinary packed Bloop program, so the `bloop` command
//! checks it too, or any other checker. That says only that its proof is
//! right. `check` also says that it is about the printer in this repository,
//! and that it proves the theorems in the `canonical` module.
//!
//! Both commands use canonical ASCII for `.bloop` and packed bytes otherwise.

use bloop_proofs::canonical;
use std::{env, fs, process::ExitCode, thread};

fn run(args: &[String]) -> Result<String, String> {
    let io = |path: &str, e: std::io::Error| format!("{path}: {e}");
    match args {
        [command, path] if command == "export" => {
            let proof = canonical::prove();
            let bytes = if path.ends_with(".bloop") {
                bloop_ascii::print(&proof)?.into_bytes()
            } else {
                bloop::pack(&bloop::encode(&proof))
            };
            fs::write(path, &bytes).map_err(|e| io(path, e))?;
            Ok(format!("{path}: {} commands, {} bytes", proof.len(), bytes.len()))
        }
        [command, path] if command == "check" => {
            let result = if path.ends_with(".bloop") {
                let text = fs::read_to_string(path).map_err(|e| io(path, e))?;
                canonical::check_text(&text)
            } else {
                let bytes = fs::read(path).map_err(|e| io(path, e))?;
                canonical::check(&bytes)
            };
            result.map_err(|e| format!("{path}: {e}"))?;
            Ok(format!("{path}: verified inverse, injectivity, canonical text and binary syntax"))
        }
        _ => Err("usage: bloop-proofs (export | check) FILE".into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    // As in the bloop CLI, term decoding and traversal recurse on calls.
    // Keep a worker panic distinguishable from a rejected certificate.
    let result = thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || run(&args))
        .expect("spawn proof worker")
        .join()
        .expect("proof worker panicked");
    match result {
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
