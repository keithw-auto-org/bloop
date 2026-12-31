//! Works with Bloop programs in named text.
//!
//! ```text
//! bloop-named-text check FILE
//! bloop-named-text verify FILE PROGRAM
//! bloop-named-text format FILE
//! bloop-named-text profile FILE
//! bloop-named-text to-binary [INPUT [OUTPUT]]
//! bloop-named-text to-text [INPUT [OUTPUT]]
//! ```
//!
//! `check` is for a file with its own proof, and `verify` for one that may have none: the
//! program, in the binary format, has to prove everything that the file states. `format`
//! lays out a file nicely, and writes it back. `profile` shows how much work it is to read a
//! file, and which functions do most of it. The other two convert between named text and the binary format. That doesn't have names, so
//! `to-text` gives default ones, and writes everything on one line.
//!
//! This relies on named text being a layer, which is proved in `proofs`. So if it accepts a
//! file, that is the text of exactly one program, and everything that this states is true.
//! `bloop-proofs --named` does the same, and also checks that proof.

use std::io::{self, Read, Write};
use std::{env, fs, process::ExitCode};

const USAGE: &str = "usage: bloop-named-text check FILE
       bloop-named-text verify FILE PROGRAM
       bloop-named-text format FILE
       bloop-named-text profile FILE
       bloop-named-text (to-binary | to-text) [INPUT [OUTPUT]]";

/// Reads a file, or standard input.
fn read(path: Option<&String>) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    match path {
        Some(path) => fs::read(path).map(|read| bytes = read),
        None => io::stdin().read_to_end(&mut bytes).map(|_| ()),
    }
    .map_err(|e| about(path, &e.to_string()))?;
    Ok(bytes)
}

/// An error about a file, or about the standard input or output.
fn about(path: Option<&String>, error: &str) -> String {
    path.map_or(error.to_string(), |path| format!("{path}: {error}"))
}

fn convert(
    convert: impl Fn(Vec<u8>) -> Result<Vec<u8>, String>, files: &[&String],
) -> Result<(), String> {
    let [input, output] = [0, 1].map(|i| files.get(i).copied());
    let bytes = convert(read(input)?).map_err(|e| about(input, &e))?;
    match output {
        Some(path) => fs::write(path, bytes),
        None => io::stdout().write_all(&bytes),
    }
    .map_err(|e| about(output, &e.to_string()))
}

fn to_binary(input: Vec<u8>) -> Result<Vec<u8>, String> {
    Ok(bloop::pack(&bloop::encode(&bloop_named_text::parse(&input)?)))
}

fn to_text(input: Vec<u8>) -> Result<Vec<u8>, String> {
    let text = bloop_named_text::to_text(&bloop::decode_bytes(&input)?)?;
    Ok((text + "\n").into_bytes())
}

fn run(args: &[&String]) -> Result<(), String> {
    let (command, files) = args.split_first().ok_or(USAGE)?;
    match (command.as_str(), files) {
        ("check", [file]) => {
            bloop_named_text::check(&read(Some(file))?).map_err(|e| about(Some(file), &e))?;
            println!("everything stated is proved");
            Ok(())
        }
        ("verify", [file, program]) => {
            let proof = bloop::decode_bytes(&read(Some(program))?);
            let proof = proof.map_err(|e| about(Some(program), &e))?;
            let count = bloop_named_text::verify(&read(Some(file))?, proof);
            println!("statements proved: {}", count.map_err(|e| about(Some(file), &e))?);
            Ok(())
        }
        ("format", [file]) => {
            let text = read(Some(file))?;
            let formatted = bloop_named_text::format(&text).map_err(|e| about(Some(file), &e))?;
            // A file that is fine already isn't touched.
            if formatted.as_bytes() != text {
                fs::write(file, formatted).map_err(|e| about(Some(file), &e.to_string()))?;
            }
            Ok(())
        }
        ("profile", [file]) => {
            let report = bloop_named_text::profile(&read(Some(file))?);
            print!("{}", report.map_err(|e| about(Some(file), &e))?);
            Ok(())
        }
        ("to-binary", files) if files.len() <= 2 => convert(to_binary, files),
        ("to-text", files) if files.len() <= 2 => convert(to_text, files),
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args.iter().collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("bloop-named-text: {e}");
            ExitCode::FAILURE
        }
    }
}
