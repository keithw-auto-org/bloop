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
        workloads.into_iter().map(|w| (w.name, w.program.len(), w))
    };
    peak::report(programs(workloads::checks()), |w| {
        assert_eq!(bloop::check_bits(&w.program).is_ok(), w.should_succeed);
    });
    peak::report(programs(workloads::prints()), |w| {
        assert_eq!(bloop_raw_text::spell(&w.program).is_ok(), w.should_succeed);
    });
    let texts = workloads::parses().into_iter().map(|(name, text)| (name, 8 * text.len(), text));
    peak::report(texts, |text| drop(bloop_raw_text::parse(text).unwrap()));
    let long = workloads::long_numbers().map(|(name, text)| (name, 8 * text.len(), text));
    peak::report(long, |text| drop(bloop_raw_text::parse(text).unwrap_err()));
    let large = workloads::large();
    let bits = bloop::encode(&large).len();
    peak::report([("claims_large", bits, large)], |program| drop(bloop_raw_text::claims(program)));
    let many = workloads::many_claims(100_000);
    let bits = bloop::encode(&many[1]).len();
    peak::report([("many_claims", bits, many)], |[claims, program]| {
        bloop::check_claims(claims, program.clone()).unwrap();
    });
}
