//! The most memory that the complete check of a text takes at once, for each of its
//! parts. The sizes are of the files that go into it. This is what each part takes on
//! top of what is there when it starts: all use the same layer, which remembers what it
//! worked out for the parts before.

#[path = "../../ascii/benches/peak/mod.rs"]
mod peak;

use bloop_proofs::{ascii, proved_ascii_by};

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    let made = ascii::prove();
    let proof = bloop::pack(&bloop::encode(&made));
    // That proof as text, over a megabyte, and only what it states.
    let spell = |program: &[bloop::Command]| bloop_ascii::spell(&bloop::encode(program)).unwrap();
    let (text, claims) = (spell(&made), spell(&ascii::claims()));
    drop(made);

    // To check the proof, from a file.
    let mut layer = None;
    peak::report([("load", 8 * proof.len(), ())], |()| {
        layer = Some(proved_ascii_by(bloop::decode_bytes(&proof).unwrap()).unwrap());
    });
    let mut layer = layer.unwrap();
    // The first time, as from the command line, and once more. By then it remembers
    // what it worked out.
    for name in ["verify_claims_first", "verify_claims_again"] {
        peak::report([(name, 8 * (claims.len() + proof.len()), ())], |()| {
            layer.verify_bytes(claims.as_bytes(), &proof).unwrap();
        });
    }
    peak::report([("read_large_text", 8 * text.len(), ())], |()| {
        layer.read(text.as_bytes()).unwrap();
    });
    peak::report([("check_large_text", 8 * text.len(), ())], |()| {
        layer.check(text.as_bytes()).unwrap();
    });
    peak::report([("verify_large_text", 8 * (text.len() + proof.len()), ())], |()| {
        layer.verify_bytes(text.as_bytes(), &proof).unwrap();
    });
    peak::report([("check_bytes", 8 * proof.len(), ())], |()| bloop::check_bytes(&proof).unwrap());
}
