//! How long the complete check of a text takes, and its parts.

use bloop::Command;
use bloop_proofs::{ascii, proved_ascii, proved_ascii_by};
use criterion::{BatchSize, Criterion, criterion_group, criterion_main};

const SMALL: &str = include_str!("../../ascii/tests/examples/append_associative.txt");

fn proved(c: &mut Criterion) {
    let mut group = c.benchmark_group("proved");
    group.sample_size(10);
    // To make the proof about canonical ASCII and check it, and only to check it.
    group.bench_function("build", |b| b.iter(|| proved_ascii().unwrap()));
    let proof = ascii::prove();
    group.bench_function("load", |b| {
        b.iter_batched(
            || proof.clone(),
            |proof| proved_ascii_by(proof).unwrap(),
            BatchSize::LargeInput,
        );
    });

    // Then to verify a text. The large proof is that one too, and the text has what it
    // states, with all the definitions of the layer.
    let mut layer = proved_ascii().unwrap();
    let large = bloop_ascii::spell(&bloop::encode(&ascii::claims())).unwrap();
    let malformed = format!("qed {} e e\n", "1".repeat(5000));
    let small_proof = bloop_ascii::parse(SMALL).unwrap();
    let pack = |program: &[Command]| bloop::pack(&bloop::encode(program));
    let texts = [
        ("small", SMALL, pack(&small_proof), true),
        ("large", &large, pack(&proof), true),
        ("malformed", &malformed, pack(&[]), false),
    ];
    for (name, text, proof, accepted) in texts {
        group.bench_function(name, |b| {
            b.iter(|| {
                assert_eq!(layer.verify_bytes(text.as_bytes(), &proof).is_ok(), accepted);
            });
        });
    }
    group.finish();
}

criterion_group!(benches, proved);
criterion_main!(benches);
