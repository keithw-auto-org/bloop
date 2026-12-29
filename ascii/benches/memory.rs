//! How much heap memory it takes, at its peak, to check each workload or to
//! print it. Unlike the times, these numbers are the same on every run:
//!
//!     cargo bench --bench memory

mod peak;
mod workloads;

use workloads::Workload;

/// The system allocator, tracking the bytes in use and their peak.

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    let programs = |workloads: Vec<Workload>| {
        workloads.into_iter().map(|w| (w.name, w.program.len(), w.program))
    };
    peak::report(programs(workloads::checks()), |program| bloop::check_bits(program).unwrap());
    // All but the last are programs.
    let mut prints = workloads::prints();
    let malformed = prints.pop().into_iter().collect();
    peak::report(programs(prints), |program| drop(bloop_ascii::spell(program).unwrap()));
    peak::report(programs(malformed), |program| drop(bloop_ascii::spell(program).unwrap_err()));
    let texts = workloads::parses().into_iter().map(|(name, text)| (name, 8 * text.len(), text));
    peak::report(texts, |text| drop(bloop_ascii::parse(text).unwrap()));
    let long = workloads::long_numbers().map(|(name, text)| (name, 8 * text.len(), text));
    peak::report(long, |text| drop(bloop_ascii::parse(text).unwrap_err()));
    let large = workloads::large();
    let bits = bloop::encode(&large).len();
    peak::report([("claims_large", bits, large)], |program| drop(bloop_ascii::claims(program)));
    let many = workloads::many_claims(100_000);
    let bits = bloop::encode(&many[1]).len();
    peak::report([("many_claims", bits, many)], |[claims, program]| {
        bloop::check_claims(claims, program.clone()).unwrap();
    });
}
