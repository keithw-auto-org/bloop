//! How long the checker takes on each workload:
//!
//!     cargo bench --bench time                              # compare with the last run
//!     cargo bench --bench time -- --save-baseline before    # keep a named baseline
//!     cargo bench --bench time -- --baseline before         # compare with it

mod workloads;

use criterion::{Criterion, criterion_group, criterion_main};

fn check(c: &mut Criterion) {
    let mut group = c.benchmark_group("check");
    for w in workloads::all() {
        group.bench_function(w.name, |b| b.iter(|| bloop::check_bits(&w.program).unwrap()));
    }
    group.finish();
}

criterion_group!(benches, check);
criterion_main!(benches);
