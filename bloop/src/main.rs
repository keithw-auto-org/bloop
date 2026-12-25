//! `bloop [FILE]`: checks a Bloop program stored in the binary format, read from
//! FILE or standard input. Exits 0 if every command checks, and 1 otherwise.
//! See `bloop::unpad` for how the bits are laid out in bytes.

use std::io::Read;
use std::process::ExitCode;
use std::{env, fs, io};

fn read_input() -> io::Result<Vec<u8>> {
    match env::args_os().nth(1) {
        Some(path) => fs::read(path),
        None => {
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes)?;
            Ok(bytes)
        }
    }
}

fn main() -> ExitCode {
    match read_input().map_err(|e| e.to_string()).and_then(|bytes| bloop::check_bytes(&bytes)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("bloop: rejected: {e}");
            ExitCode::FAILURE
        }
    }
}
