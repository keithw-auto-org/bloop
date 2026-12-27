//! The most memory that the complete check of a large text takes at once.

#[path = "../../ascii/benches/peak/mod.rs"]
mod peak;

use bloop_proofs::{canonical, certified_ascii_by, meaning};
use std::cell::RefCell;

fn main() {
    // The proof about MEANING, whose text is over a megabyte.
    let large = meaning::prove();
    let bits = bloop::encode(&large);
    let (binary, text) = (bloop::pack(&bits), bloop_ascii::spell(&bits).unwrap());
    let ascii = RefCell::new(certified_ascii_by(canonical::prove(), large).unwrap());
    // The first time, it remembers how to read each kind of line.
    ascii.borrow_mut().verify_bytes(text.as_bytes(), &binary).unwrap();
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    peak::report([("verify_bytes", bits.len(), ())], |()| {
        ascii.borrow_mut().verify_bytes(text.as_bytes(), &binary).unwrap();
    });
    peak::report([("verify_text", bits.len(), ())], |()| {
        ascii.borrow_mut().verify_text(text.as_bytes(), text.as_bytes()).unwrap();
    });
    peak::report([("check_bytes", bits.len(), ())], |()| bloop::check_bytes(&binary).unwrap());
}
