//! The most memory that the complete check of a text takes at once, for each of its
//! parts. The sizes are of the files that go into it.

#[path = "../../ascii/benches/peak/mod.rs"]
mod peak;

use bloop_proofs::{ascii, proved_ascii_by};
use std::cell::RefCell;

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    let proof = bloop::pack(&bloop::encode(&ascii::prove()));
    // What that proof states, with all the definitions of the layer.
    let text = bloop_ascii::spell(&bloop::encode(&ascii::claims())).unwrap();

    // To check the proof, from a file.
    let layer = RefCell::new(None);
    peak::report([("load", 8 * proof.len(), ())], |()| {
        *layer.borrow_mut() = Some(proved_ascii_by(bloop::decode_bytes(&proof).unwrap()).unwrap());
    });
    // The first check after that, as from the command line, and one more. By then it
    // remembers what it worked out.
    for name in ["verify_first", "verify_again"] {
        peak::report([(name, 8 * (text.len() + proof.len()), ())], |()| {
            let mut layer = layer.borrow_mut();
            layer.as_mut().unwrap().verify_bytes(text.as_bytes(), &proof).unwrap();
        });
    }
    peak::report([("check_bytes", 8 * proof.len(), ())], |()| bloop::check_bytes(&proof).unwrap());
}
