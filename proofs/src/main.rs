//! Verifies what a program in raw text or named text states, with a proof that this is a
//! layer.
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
//! which is what is proved. `bloop-raw-text verify` does the same, but doesn't check that
//! raw text is a layer.
//!
//! Most of the time goes to making the proof about raw text. It can also be
//! made once, and is checked again whenever it's used:
//!
//! ```text
//! cargo run --release -p bloop-proofs -- export raw-text.bin
//! cargo run --release -p bloop-proofs -- check raw-text.bin
//! cargo run --release -p bloop-proofs -- verify text.bloop program.bin --with raw-text.bin
//! ```
//!
//! For named text, `--named` comes first:
//!
//! ```text
//! cargo run --release -p bloop-proofs -- --named verify text.bloop
//! cargo run --release -p bloop-proofs -- --named export named-text.bin
//! ```
//!
//! The exported proof is an ordinary Bloop program, which the `bloop` command checks as well. `check`
//! also makes sure that it says what it has to. A file that ends in `.bloop` is read
//! and written as text of the same kind, and any other in the binary format.

use bloop::{Command, ProvedLayer, Wrong};
use bloop_proofs::*;
use std::{env, fs, process::ExitCode};

const USAGE: &str = "usage: bloop-proofs [--named] verify TEXT [PROGRAM] [--with PROOF]
       bloop-proofs [--named] (export | check) PROOF";

/// A kind of text, and its proof.
struct Kind {
    name: &'static str,
    prove: fn() -> Vec<Command>,
    by: fn(Vec<Command>) -> bloop::Result<ProvedLayer>,
    from: fn(&[u8]) -> bloop::Result<ProvedLayer>,
    parse: fn(&[u8]) -> Result<Vec<Command>, String>,
    print: fn(&[Command]) -> Result<String, String>,
    explain: fn(&[u8], Wrong) -> String,
}

const RAW: Kind = Kind {
    name: "raw text",
    prove: raw_text::prove,
    by: proved_raw_text_by,
    from: proved_raw_text_from,
    parse: |text| {
        let text = std::str::from_utf8(text).map_err(|e| e.to_string())?;
        bloop_raw_text::parse(text)
    },
    print: |program| bloop_raw_text::spell(&bloop::encode(program)),
    explain: |text, wrong| match (wrong, std::str::from_utf8(text)) {
        (Wrong::Text, Err(_)) => "not raw text".into(),
        (Wrong::Text, Ok(text)) => bloop_raw_text::explain(text, Wrong::Text),
        (wrong, _) => bloop_raw_text::explain("", wrong),
    },
};

const NAMED: Kind = Kind {
    name: "named text",
    prove: named_text::prove,
    by: proved_named_text_by,
    from: proved_named_text_from,
    parse: bloop_named_text::parse,
    print: bloop_named_text::to_text,
    explain: bloop_named_text::explain,
};

fn is_text(path: &str) -> bool {
    path.ends_with(".bloop")
}

fn about(path: &str, what: impl std::fmt::Display) -> String {
    format!("{path}: {what}")
}

fn read(path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| about(path, e))
}

fn export(kind: &Kind, path: &str) -> Result<String, String> {
    let proof = (kind.prove)();
    let bytes = if is_text(path) {
        (kind.print)(&proof)?.into_bytes()
    } else {
        bloop::pack(&bloop::encode(&proof))
    };
    fs::write(path, &bytes).map_err(|e| about(path, e))?;
    Ok(format!("{path}: {} commands, {} bytes", proof.len(), bytes.len()))
}

/// The layer, with the proof in a file.
fn proved_by_file(kind: &Kind, path: &str) -> Result<ProvedLayer, String> {
    let bytes = read(path)?;
    let layer = if is_text(path) {
        (kind.parse)(&bytes).and_then(kind.by)
    } else {
        (kind.from)(&bytes)
    };
    layer.map_err(|e| about(path, e))
}

fn check(kind: &Kind, path: &str) -> Result<String, String> {
    proved_by_file(kind, path)?;
    Ok(format!("{path}: verified that {} is a layer", kind.name))
}

fn verify(kind: &Kind, mut layer: ProvedLayer, path: &str, proof: Option<&str>) -> Result<String, String> {
    let explain = |path: &str, text: &[u8], wrong| match wrong {
        Wrong::Text => about(path, (kind.explain)(text, wrong)),
        _ => (kind.explain)(text, wrong),
    };
    let text = read(path)?;
    let Some(proof_path) = proof else {
        layer.check(&text).map_err(|wrong| explain(path, &text, wrong))?;
        return Ok("everything stated is proved".into());
    };
    let proof = read(proof_path)?;
    // The proof is what its text says too, if it's a text.
    let stated = if is_text(proof_path) {
        let proof = layer.read(&proof).map_err(|wrong| explain(proof_path, &proof, wrong))?;
        layer.verify(&text, proof)
    } else {
        layer.verify_bytes(&text, &proof)
    };
    let stated = stated.map_err(|wrong| explain(path, &text, wrong))?;
    Ok(format!("statements proved: {}", bloop_raw_text::count_statements(&stated)))
}

fn run(args: &[&str]) -> Result<String, String> {
    let (kind, args) = match args {
        ["--named", args @ ..] => (&NAMED, args),
        _ => (&RAW, args),
    };
    match args {
        ["export", path] => export(kind, path),
        ["check", path] => check(kind, path),
        ["verify", files @ .., "--with", proof] if matches!(files.len(), 1 | 2) => {
            verify(kind, proved_by_file(kind, proof)?, files[0], files.get(1).copied())
        }
        ["verify", files @ ..] if matches!(files.len(), 1 | 2) => {
            verify(kind, (kind.by)((kind.prove)())?, files[0], files.get(1).copied())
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
