//! How long it takes to check each workload, or to print or parse it:
//!
//!     cargo bench --bench time                              # compare with the last run
//!     cargo bench --bench time -- --save-baseline before    # keep a named baseline
//!     cargo bench --bench time -- --baseline before         # compare with it

mod workloads;

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};

fn check(c: &mut Criterion) {
    let mut group = c.benchmark_group("check");
    for w in workloads::checks() {
        group.bench_function(w.name, |b| b.iter(|| bloop::check_bits(&w.program).unwrap()));
    }
    group.finish();
}

fn print(c: &mut Criterion) {
    let mut group = c.benchmark_group("print");
    // Printing takes longer, so repeat it as few times as criterion allows.
    group.sample_size(10);
    for w in workloads::prints() {
        let is_program = w.name != "print_malformed_end";
        group.bench_function(w.name, |b| {
            b.iter(|| assert_eq!(bloop_ascii::spell(&w.program).is_ok(), is_program));
        });
    }
    group.finish();
}

fn parse(c: &mut Criterion) {
    let mut group = c.benchmark_group("parse");
    group.sample_size(10);
    for (name, text) in workloads::parses() {
        group.bench_function(name, |b| b.iter(|| bloop_ascii::parse(&text).unwrap()));
    }
    group.finish();
}

fn long_numbers(c: &mut Criterion) {
    let mut group = c.benchmark_group("long_numbers");
    group.sample_size(10);
    for (name, text) in workloads::long_numbers() {
        group.bench_function(name, |b| b.iter(|| bloop_ascii::parse(&text).unwrap_err()));
    }
    group.finish();
}

fn claims(c: &mut Criterion) {
    let mut group = c.benchmark_group("claims");
    group.sample_size(10);
    let large = workloads::large();
    group.bench_function("claims_large", |b| b.iter(|| bloop_ascii::claims(&large)));
    let [claims, program] = workloads::many_claims(10_000);
    // Not the time to copy the program.
    group.bench_function("many_claims", |b| {
        b.iter_batched(
            || program.clone(),
            |program| bloop::check_claims(&claims, program).unwrap(),
            BatchSize::LargeInput,
        );
    });
    group.finish();
}

criterion_group!(benches, check, print, parse, long_numbers, claims);
criterion_main!(benches);
