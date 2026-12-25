//! How long it takes to check each workload, or to print it:
//!
//!     cargo bench --bench time                              # compare with the last run
//!     cargo bench --bench time -- --save-baseline before    # keep a named baseline
//!     cargo bench --bench time -- --baseline before         # compare with it

mod workloads;

use criterion::{Criterion, criterion_group, criterion_main};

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
        group.bench_function(w.name, |b| b.iter(|| bloop_ascii::spell(&w.program).unwrap()));
    }
    let w = workloads::damaged();
    group.bench_function(w.name, |b| b.iter(|| bloop_ascii::spell(&w.program).unwrap_err()));
    group.finish();
}

criterion_group!(benches, check, print);
criterion_main!(benches);
