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
//! There is also a complete check of some claims in canonical ASCII:
//!
//! ```text
//! cargo run --release -p bloop-proofs -- verify claims.bloop program.bin
//! cargo run --release -p bloop-proofs -- verify claims.bloop program.bin canonical.bin meaning.bin
//! ```
//!
//! That checks both proofs first, and only then the claims. The first command makes
//! the proofs too, which takes most of the time. The other uses exported ones. So if it accepts the
//! program, the claims that a person sees in the file are true: see
//! `Certified::verify` in `bloop/src/certified.rs`, which is what is proved.
//! `bloop-ascii verify` does the same without checking those proofs again.
//!
//! `export` writes canonical ASCII instead if the file's name ends in `.bloop`,
//! and `check` reads that.

use bloop::{Command, VerifyError, Wrong};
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

/// Reads a program, in the binary format or as text.
fn read_program(path: &str) -> Result<Vec<Command>, String> {
    let named = |e: String| format!("{path}: {e}");
    let bytes = fs::read(path).map_err(|e| named(e.to_string()))?;
    let program = if path.ends_with(".bloop") {
        let text = String::from_utf8(bytes).map_err(|e| e.to_string());
        text.and_then(|text| bloop_ascii::parse(&text))
    } else {
        bloop::decode_bytes(&bytes)
    };
    program.map_err(named)
}

fn verify(claims: &str, program: &str, proofs: &[String]) -> Result<String, String> {
    let named = |path: &str, e: String| format!("{path}: {e}");
    let read = |path: &str| fs::read(path).map_err(|e| named(path, e.to_string()));
    let mut ascii = match proofs {
        [canonical, meaning] => {
            bloop_proofs::certified_ascii_by(read_program(canonical)?, read_program(meaning)?)?
        }
        _ => bloop_proofs::certified_ascii()?,
    };
    let [source, proof] = [read(claims)?, read(program)?];
    let claimed = if program.ends_with(".bloop") {
        ascii.verify_text(&source, &proof)
    } else {
        ascii.verify_bytes(&source, &proof).map_err(|wrong| match wrong {
            Wrong::Line(i) => VerifyError::SourceLine(i),
            Wrong::Other(why) => VerifyError::Other(why),
        })
    };
    let not_canonical = |path, i| named(path, format!("line {}: not canonical ASCII", i + 1));
    let claimed = claimed.map_err(|error| match error {
        VerifyError::SourceLine(i) => not_canonical(claims, i),
        VerifyError::ProgramLine(i) => not_canonical(program, i),
        VerifyError::Other(why) => why,
    })?;
    let count = claimed.iter().filter(|command| matches!(command, Command::Qed(..))).count();
    Ok(format!("statements proved: {count}"))
}

fn run(args: &[String]) -> Result<String, String> {
    match args {
        [command, claims, program, proofs @ ..]
            if command == "verify" && matches!(proofs.len(), 0 | 2) =>
        {
            return verify(claims, program, proofs);
        }
        _ => {}
    }
    let [command, name, path] = args else {
        return Err("usage: bloop-proofs (export | check) (canonical | meaning) FILE\n       \
            bloop-proofs verify CLAIMS PROGRAM [CANONICAL MEANING]".into());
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
            let program = read_program(path)?;
            bloop::check_claims(&(certificate.claims)(), program).map_err(named)?;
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
