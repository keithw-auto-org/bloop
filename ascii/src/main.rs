//! Works with Bloop programs in canonical ASCII.
//!
//! ```text
//! bloop-ascii to-binary [INPUT [OUTPUT]]
//! bloop-ascii to-ascii [INPUT [OUTPUT]]
//! bloop-ascii claims [INPUT [OUTPUT]]
//! bloop-ascii verify CLAIMS PROGRAM
//! ```
//!
//! The first two convert between canonical ASCII and the binary format, with
//! the printer that defines canonical ASCII and the parser that is proved to
//! undo it. They don't check the program's proofs, which is what `bloop` is for.
//!
//! `claims` gives what a program in canonical ASCII defines and claims, without
//! its proof. That is all that a person has to read. `verify` checks that a
//! program in the binary format proves what is claimed in canonical ASCII,
//! whoever made the program, and however.
//!
//! These read standard input and write standard output, unless given files.

use std::io::{Read, Write};
use std::{env, fs, io, process::ExitCode};

const USAGE: &str = "usage: bloop-ascii (to-binary | to-ascii | claims) [INPUT [OUTPUT]]
       bloop-ascii verify CLAIMS PROGRAM";

fn text(bytes: Vec<u8>) -> Result<String, String> {
    String::from_utf8(bytes).map_err(|_| "the input isn't ASCII".into())
}

fn to_binary(input: Vec<u8>) -> Result<Vec<u8>, String> {
    let program = bloop_ascii::parse(&text(input)?)?;
    Ok(bloop::pack(&bloop::encode(&program)))
}

fn to_ascii(input: Vec<u8>) -> Result<Vec<u8>, String> {
    bloop_ascii::spell(&bloop::unpad(&input)?).map(String::into_bytes)
}

fn claims(input: Vec<u8>) -> Result<Vec<u8>, String> {
    let claims = bloop_ascii::claims(&bloop_ascii::parse(&text(input)?)?)?;
    bloop_ascii::spell(&bloop::encode(&claims)).map(String::into_bytes)
}

/// Reads a file, or standard input.
fn read(path: Option<&String>) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    match path {
        Some(path) => fs::read(path).map(|read| bytes = read),
        None => io::stdin().read_to_end(&mut bytes).map(|_| ()),
    }
    .map_err(|e| named(path, "standard input", &e.to_string()))?;
    Ok(bytes)
}

/// An error about a file, or what is used without one.
fn named(path: Option<&String>, default: &str, error: &str) -> String {
    format!("{}: {error}", path.map_or(default, |path| path))
}

fn convert(
    convert: impl Fn(Vec<u8>) -> Result<Vec<u8>, String>,
    input: Option<&String>,
    output: Option<&String>,
) -> Result<(), String> {
    let bytes = convert(read(input)?).map_err(|e| named(input, "standard input", &e))?;
    match output {
        Some(path) => fs::write(path, bytes),
        None => io::stdout().write_all(&bytes),
    }
    .map_err(|e| named(output, "standard output", &e.to_string()))
}

fn verify(claims: &String, program: &String) -> Result<(), String> {
    let source = text(read(Some(claims))?).map_err(|e| named(Some(claims), "", &e))?;
    let commands = bloop::unpad(&read(Some(program))?).and_then(|bits| bloop::decode(&bits));
    let commands = commands.map_err(|e| named(Some(program), "", &e))?;
    let count = bloop_ascii::verify(&source, commands)?;
    println!("statements proved: {count}");
    Ok(())
}

fn run(args: &[&String]) -> Result<(), String> {
    let (command, files) = args.split_first().ok_or(USAGE)?;
    match (command.as_str(), files) {
        ("to-binary", [] | [_] | [_, _]) => convert(to_binary, get(files, 0), get(files, 1)),
        ("to-ascii", [] | [_] | [_, _]) => convert(to_ascii, get(files, 0), get(files, 1)),
        ("claims", [] | [_] | [_, _]) => convert(claims, get(files, 0), get(files, 1)),
        ("verify", [claims, program]) => verify(claims, program),
        _ => Err(USAGE.into()),
    }
}

fn get<'a>(files: &[&'a String], i: usize) -> Option<&'a String> {
    files.get(i).copied()
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args.iter().collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("bloop-ascii: {e}");
            ExitCode::FAILURE
        }
    }
}
