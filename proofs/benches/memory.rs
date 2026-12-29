//! The most memory that the complete check of a text takes at once, for each of its
//! parts. The sizes are of the files that go into it. This is what each part takes on
//! top of what is there when it starts: all use the same layer, which remembers what it
//! worked out for the parts before.

#[path = "../../raw-text/benches/peak/mod.rs"]
mod peak;

use bloop::{Command, Eqn, Fact};
use bloop_proofs::{raw_text, proved_raw_text_from};

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    let made = raw_text::prove();
    let proof = bloop::pack(&bloop::encode(&made));
    // That proof as text, over a megabyte, and only what it states.
    let spell = |program: &[Command]| bloop_raw_text::spell(&bloop::encode(program)).unwrap();
    let (text, claims) = (spell(&made), spell(&raw_text::claims()));
    drop(made);

    // To check the proof, from a file.
    let mut layer = None;
    peak::report([("load", 8 * proof.len(), ())], |()| {
        layer = Some(proved_raw_text_from(&proof).unwrap());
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

    // The same steps 16 times. That takes longer to check, but there isn't more to
    // remember at once, so it shouldn't need much more memory.
    let long = repeated(&proof, 16);
    peak::report([("check_bytes_x16", 8 * long.len(), ())], |()| bloop::check_bytes(&long).unwrap());
}

/// A program with the same definitions, and all other commands this many times. Each time,
/// they cite the theorems that were made then.
fn repeated(program: &[u8], times: u32) -> Vec<u8> {
    let program = bloop::decode_bytes(program).unwrap();
    let makes = |c: &&Command| matches!(c, Command::Rewrite(..) | Command::Induct(..));
    let theorems = program.iter().filter(makes).count() as u32;
    let (definitions, steps): (Vec<_>, Vec<_>) =
        program.into_iter().partition(|c| matches!(c, Command::Define(_)));
    let again = |time| steps.iter().map(move |step| later(step, time * theorems));
    let all: Vec<_> = definitions.into_iter().chain((0..times).flat_map(again)).collect();
    bloop::pack(&bloop::encode(&all))
}

/// A command that cites theorems that come this many later.
fn later(command: &Command, by: u32) -> Command {
    let eqn = |eqn: &Eqn| match eqn {
        Eqn::Thm(n) => Eqn::Thm(n + by),
        of_function => *of_function,
    };
    let fact = |fact: &Fact| match fact {
        Fact::Eqn(e) => Fact::Eqn(eqn(e)),
        term => term.clone(),
    };
    match command {
        Command::Define(bodies) => Command::Define(bodies.clone()),
        Command::Rewrite(f, path, e) => {
            Command::Rewrite(fact(f), path.clone(), e.as_ref().map(eqn))
        }
        Command::Induct(f, p, t, facts) => {
            Command::Induct(*f, p.clone(), t.clone(), facts.each_ref().map(fact))
        }
        Command::Qed(e, l, r) => Command::Qed(eqn(e), l.clone(), r.clone()),
    }
}
