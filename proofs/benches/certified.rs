//! How long the complete check of a text takes, and its parts.

use bloop::Command;
use bloop_proofs::{canonical, certified_ascii, certified_ascii_by, meaning};
use criterion::{BatchSize, Criterion, criterion_group, criterion_main};

const SMALL: &str = include_str!("../../ascii/tests/examples/append_associative.txt");

fn certified(c: &mut Criterion) {
    let mut group = c.benchmark_group("certified");
    group.sample_size(10);
    // To make the two proofs and check them, and only to check them.
    group.bench_function("build", |b| b.iter(|| certified_ascii().unwrap()));
    let proofs = [canonical::prove(), meaning::prove()];
    group.bench_function("load", |b| {
        b.iter_batched(
            || proofs.clone(),
            |[canonical, meaning]| certified_ascii_by(canonical, meaning).unwrap(),
            BatchSize::LargeInput,
        );
    });

    // Then to verify a source.
    let mut ascii = certified_ascii().unwrap();
    let mut verify = |name: &str, source: &str, program: Vec<Command>, accepted: bool| {
        group.bench_function(name, |b| {
            b.iter_batched(
                || program.clone(),
                |program| assert_eq!(ascii.verify(source.as_bytes(), program).is_ok(), accepted),
                BatchSize::LargeInput,
            );
        });
    };
    verify("small", SMALL, bloop_ascii::parse(SMALL).unwrap(), true);
    // The proof about MEANING, whose text is over a megabyte.
    let [_, large] = proofs;
    let text = bloop_ascii::spell(&bloop::encode(&large)).unwrap();
    verify("large", &text, large, true);
    // This looks like a number with thousands of digits, up to the limit.
    let malformed = format!("qed {} e e\n", "1".repeat(5000));
    verify("malformed", &malformed, Vec::new(), false);
    group.finish();
}

criterion_group!(benches, certified);
criterion_main!(benches);
