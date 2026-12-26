//! Exports a proof as a certificate, or checks one.
//!
//! ```text
//! cargo run --release -p bloop-proofs -- export canonical canonical.bin
//! cargo run --release -p bloop-proofs -- check canonical canonical.bin
//! ```
//!
//! There are two:
//!
//! - `canonical` is about the printer and the parser of canonical ASCII;
//! - `meaning` is about the function that says what a program claims.
//!
//! A certificate is an ordinary packed Bloop program, so the `bloop` command
//! checks it too, or any other checker. That says only that its proof is
//! right. `check` also says that it proves what it should, about the functions
//! in this repository.
//!
//! `export` writes canonical ASCII instead if the file's name ends in `.bloop`,
//! and `check` reads that.

use bloop::Command;
use bloop_proofs::{canonical, meaning};
use std::{env, fs, process::ExitCode};

/// A proof, what it has to prove, and that in words.
struct Certificate {
    prove: fn() -> Vec<Command>,
    claims: fn() -> Vec<Command>,
    about: &'static str,
}

fn certificate(name: &str) -> Result<Certificate, String> {
    match name {
        "canonical" => Ok(Certificate {
            prove: canonical::prove,
            claims: canonical::claims,
            about: "the printer and parser, one by one and joined, and the binary syntax",
        }),
        "meaning" => Ok(Certificate {
            prove: meaning::prove,
            claims: meaning::claims,
            about: "what a program claims, by its text, and joined",
        }),
        _ => Err(format!("there is no certificate {name}, but canonical and meaning")),
    }
}

fn run(args: &[String]) -> Result<String, String> {
    let [command, name, path] = args else {
        return Err("usage: bloop-proofs (export | check) (canonical | meaning) FILE".into());
    };
    let certificate = certificate(name)?;
    let in_ascii = path.ends_with(".bloop");
    let named = |e: String| format!("{path}: {e}");
    match command.as_str() {
        "export" => {
            let proof = (certificate.prove)();
            let bits = bloop::encode(&proof);
            let bytes =
                if in_ascii { bloop_ascii::spell(&bits)?.into_bytes() } else { bloop::pack(&bits) };
            fs::write(path, &bytes).map_err(|e| named(e.to_string()))?;
            Ok(format!("{path}: {} commands, {} bytes", proof.len(), bytes.len()))
        }
        "check" => {
            let bytes = fs::read(path).map_err(|e| named(e.to_string()))?;
            let program = if in_ascii {
                let text = String::from_utf8(bytes).map_err(|e| e.to_string());
                text.and_then(|text| bloop_ascii::parse(&text))
            } else {
                bloop::unpad(&bytes).and_then(|bits| bloop::decode(&bits))
            };
            bloop::check_claims(&(certificate.claims)(), program.map_err(named)?).map_err(named)?;
            Ok(format!("{path}: verified {}", certificate.about))
        }
        _ => Err(format!("there is no command {command}, but export and check")),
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
