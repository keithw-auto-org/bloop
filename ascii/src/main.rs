//! Converts Bloop programs between canonical ASCII and the binary format.
//!
//! ```text
//! bloop-ascii to-binary [INPUT [OUTPUT]]
//! bloop-ascii to-ascii [INPUT [OUTPUT]]
//! ```
//!
//! These read standard input and write standard output, unless given files.
//!
//! The Bloop printer defines canonical ASCII, and both directions use it:
//! `to-ascii` prints with it, and `to-binary` checks that it prints the binary
//! as exactly the input. So whatever comes out is right by definition. Neither
//! checks the program's proofs, which is what `bloop` is for.

use std::io::{Read, Write};
use std::{env, fs, io, process::ExitCode};

const USAGE: &str = "usage: bloop-ascii (to-binary | to-ascii) [INPUT [OUTPUT]]";

fn to_binary(text: Vec<u8>) -> Result<Vec<u8>, String> {
    let text = String::from_utf8(text).map_err(|_| "the input isn't ASCII")?;
    let program = bloop_ascii::certify(&text)?;
    Ok(bloop::pack(&bloop::encode(&program)))
}

fn to_ascii(binary: Vec<u8>) -> Result<Vec<u8>, String> {
    bloop_ascii::spell(&bloop::unpad(&binary)?).map(String::into_bytes)
}

fn run(args: &[String]) -> Result<(), String> {
    let (command, input, output) = match args {
        [command] => (command, None, None),
        [command, input] => (command, Some(input), None),
        [command, input, output] => (command, Some(input), Some(output)),
        _ => return Err(USAGE.into()),
    };
    let convert = match command.as_str() {
        "to-binary" => to_binary,
        "to-ascii" => to_ascii,
        _ => return Err(USAGE.into()),
    };
    let name = |file: Option<&String>, default: &str| file.cloned().unwrap_or(default.into());
    let mut bytes = Vec::new();
    match input {
        Some(path) => fs::read(path).map(|read| bytes = read),
        None => io::stdin().read_to_end(&mut bytes).map(|_| ()),
    }
    .map_err(|e| format!("{}: {e}", name(input, "standard input")))?;
    let bytes = convert(bytes).map_err(|e| format!("{}: {e}", name(input, "standard input")))?;
    match output {
        Some(path) => fs::write(path, bytes),
        None => io::stdout().write_all(&bytes),
    }
    .map_err(|e| format!("{}: {e}", name(output, "standard output")))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("bloop-ascii: {e}");
            ExitCode::FAILURE
        }
    }
}
