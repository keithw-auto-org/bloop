//! The most memory that the complete check of a large text takes at once, for each
//! of its parts. The sizes are of the files that go into it.

#[path = "../../ascii/benches/peak/mod.rs"]
mod peak;

use bloop_proofs::{canonical, certified_ascii_by, meaning};
use std::cell::RefCell;

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    let proofs = [canonical::prove(), meaning::prove()];
    let packed = proofs.each_ref().map(|proof| bloop::pack(&bloop::encode(proof)));
    // The proof about MEANING, whose text is over a megabyte.
    let text = bloop_ascii::spell(&bloop::encode(&proofs[1])).unwrap();
    let binary = &packed[1];
    drop(proofs);

    // To check the two proofs, from files.
    let ascii = RefCell::new(None);
    let size = |files: &[&[u8]]| 8 * files.iter().map(|file| file.len()).sum::<usize>();
    peak::report([("load", size(&[&packed[0], &packed[1]]), ())], |()| {
        let [canonical, meaning] = packed.each_ref().map(|file| bloop::decode_bytes(file).unwrap());
        *ascii.borrow_mut() = Some(certified_ascii_by(canonical, meaning).unwrap());
    });
    // The first check after that, as from the command line, and one more. By then
    // it remembers how to read each kind of line.
    let both = size(&[text.as_bytes(), binary]);
    let verify = || {
        let mut ascii = ascii.borrow_mut();
        ascii.as_mut().unwrap().verify_bytes(text.as_bytes(), binary).unwrap();
    };
    peak::report([("verify_bytes_first", both, ())], |()| verify());
    peak::report([("verify_bytes_again", both, ())], |()| verify());
    let both = size(&[text.as_bytes(), text.as_bytes()]);
    peak::report([("verify_text_again", both, ())], |()| {
        let mut ascii = ascii.borrow_mut();
        ascii.as_mut().unwrap().verify_text(text.as_bytes(), text.as_bytes()).unwrap();
    });
    peak::report([("check_bytes", size(&[binary]), ())], |()| bloop::check_bytes(binary).unwrap());
}
