//! `bloop [FILE]`: checks a Bloop program stored in the binary format, read from
//! FILE or standard input. Exits 0 if every command checks, and 1 otherwise.
//! See `bloop::unpad` for how the bits are laid out in bytes.

use std::io::Read;
use std::process::ExitCode;
use std::{env, fs, io, thread};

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
    // Normalization keeps its own stack on the heap, but decoding and other
    // operations on terms recurse on the nesting of calls, so check on a
    // thread with a generous stack. A panic there (which would be a checker
    // bug) still means reject.
    let result = thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(|| bloop::check_bytes(&read_input().map_err(|e| e.to_string())?))
        .expect("spawn checker thread")
        .join()
        .unwrap_or_else(|_| Err("internal error".into()));
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("bloop: rejected: {e}");
            ExitCode::FAILURE
        }
    }
}
