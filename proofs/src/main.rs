//! Verifies what a text in canonical ASCII states, with a proof that canonical ASCII
//! is a layer.
//!
//! ```text
//! cargo run --release -p bloop-proofs -- verify text.bloop
//! cargo run --release -p bloop-proofs -- verify text.bloop program.bin
//! ```
//!
//! The first is for a text that has its own proof. The other is for one that may have
//! none, like a list of claims: the program has to prove everything that it states.
//!
//! If this accepts them, the text is what the printer prints for exactly one program,
//! and everything that this states is true. See `ProvedLayer` in `bloop/src/layer.rs`,
//! which is what is proved. `bloop-ascii verify` does the same, but doesn't check that
//! canonical ASCII is a layer.
//!
//! Most of the time goes to making the proof about canonical ASCII. It can also be
//! made once, and is checked again whenever it's used:
//!
//! ```text
//! cargo run --release -p bloop-proofs -- export ascii.bin
//! cargo run --release -p bloop-proofs -- check ascii.bin
//! cargo run --release -p bloop-proofs -- verify text.bloop program.bin --with ascii.bin
//! ```
//!
//! That is an ordinary Bloop program, which the `bloop` command checks as well. `check`
//! also makes sure that it says what it has to. A file that ends in `.bloop` is read
//! and written as canonical ASCII, and any other in the binary format.

use bloop::{Command, ProvedLayer, Wrong};
use bloop_proofs::{ascii, proved_ascii, proved_ascii_by, proved_ascii_from};
use std::{env, fs, process::ExitCode};

const USAGE: &str = "usage: bloop-proofs verify TEXT [PROGRAM] [--with PROOF]
       bloop-proofs (export | check) PROOF";

fn is_text(path: &str) -> bool {
    path.ends_with(".bloop")
}

fn read(path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("{path}: {e}"))
}

fn read_program(path: &str) -> Result<Vec<Command>, String> {
    let bytes = read(path)?;
    let program = if is_text(path) {
        let text = String::from_utf8(bytes).map_err(|e| e.to_string());
        text.and_then(|text| bloop_ascii::parse(&text))
    } else {
        bloop::decode_bytes(&bytes)
    };
    program.map_err(|e| format!("{path}: {e}"))
}

fn export(path: &str) -> Result<String, String> {
    let proof = ascii::prove();
    let bits = bloop::encode(&proof);
    let bytes = if is_text(path) {
        bloop_ascii::spell(&bits)?.into_bytes()
    } else {
        bloop::pack(&bits)
    };
    fs::write(path, &bytes).map_err(|e| format!("{path}: {e}"))?;
    Ok(format!("{path}: {} commands, {} bytes", proof.len(), bytes.len()))
}

/// Canonical ASCII as a layer, with the proof in a file.
fn proved_by_file(path: &str) -> Result<ProvedLayer, String> {
    let layer = if is_text(path) {
        proved_ascii_by(read_program(path)?)
    } else {
        proved_ascii_from(&read(path)?)
    };
    layer.map_err(|e| format!("{path}: {e}"))
}

fn check(path: &str) -> Result<String, String> {
    proved_by_file(path)?;
    Ok(format!("{path}: verified that canonical ASCII is a layer"))
}

/// What is wrong with a text, by its name.
fn explain(path: &str, text: &[u8], wrong: Wrong) -> String {
    match (wrong, std::str::from_utf8(text)) {
        (Wrong::Text, Err(_)) => format!("{path}: not canonical ASCII"),
        (Wrong::Text, Ok(text)) => format!("{path}: {}", bloop_ascii::explain(text, Wrong::Text)),
        (wrong, _) => bloop_ascii::explain("", wrong),
    }
}

fn verify(mut ascii: ProvedLayer, path: &str, proof: Option<&str>) -> Result<String, String> {
    let text = read(path)?;
    let Some(proof_path) = proof else {
        ascii.check(&text).map_err(|wrong| explain(path, &text, wrong))?;
        return Ok("everything stated is proved".into());
    };
    let proof = read(proof_path)?;
    // The proof is what its text says too, if it's a text.
    let stated = if is_text(proof_path) {
        let proof = ascii.read(&proof).map_err(|wrong| explain(proof_path, &proof, wrong))?;
        ascii.verify(&text, proof)
    } else {
        ascii.verify_bytes(&text, &proof)
    };
    let stated = stated.map_err(|wrong| explain(path, &text, wrong))?;
    Ok(format!("statements proved: {}", bloop_ascii::count_statements(&stated)))
}

fn run(args: &[&str]) -> Result<String, String> {
    match args {
        ["export", path] => export(path),
        ["check", path] => check(path),
        ["verify", files @ .., "--with", proof] if matches!(files.len(), 1 | 2) => {
            verify(proved_by_file(proof)?, files[0], files.get(1).copied())
        }
        ["verify", files @ ..] if matches!(files.len(), 1 | 2) => {
            verify(proved_ascii()?, files[0], files.get(1).copied())
        }
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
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
