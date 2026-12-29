//! How long the complete check of a text takes, and its parts.

use bloop::Command;
use bloop_proofs::{raw_text, proved_raw_text, proved_raw_text_from};
use criterion::{Criterion, criterion_group, criterion_main};

const SMALL: &str = include_str!("../../raw-text/tests/examples/append_associative.txt");

fn proved(c: &mut Criterion) {
    let mut group = c.benchmark_group("proved");
    group.sample_size(10);
    // To make the proof about raw text and check it, and only to check it.
    group.bench_function("build", |b| b.iter(|| proved_raw_text().unwrap()));
    let proof = raw_text::prove();
    let packed = bloop::pack(&bloop::encode(&proof));
    group.bench_function("load", |b| b.iter(|| proved_raw_text_from(&packed).unwrap()));

    // Then to verify a text. The claims are what that proof states, with all the
    // definitions of the layer.
    let mut layer = proved_raw_text().unwrap();
    let spell = |program: &[Command]| bloop_raw_text::spell(&bloop::encode(program)).unwrap();
    let claims = spell(&raw_text::claims());
    let malformed = format!("qed {} e e\n", "1".repeat(5000));
    let small_proof = bloop_raw_text::parse(SMALL).unwrap();
    let pack = |program: &[Command]| bloop::pack(&bloop::encode(program));
    let texts = [
        ("small", SMALL, pack(&small_proof), true),
        ("verify_large_claims", &claims, pack(&proof), true),
        ("malformed", &malformed, pack(&[]), false),
    ];
    for (name, text, proof, accepted) in texts {
        group.bench_function(name, |b| {
            b.iter(|| {
                assert_eq!(layer.verify_bytes(text.as_bytes(), &proof).is_ok(), accepted);
            });
        });
    }
    // The whole proof as text, over a megabyte.
    let (text, packed) = (spell(&proof), pack(&proof));
    group.bench_function("read_large_text", |b| {
        b.iter(|| layer.read(text.as_bytes()).unwrap());
    });
    group.bench_function("check_large_text", |b| {
        b.iter(|| layer.check(text.as_bytes()).unwrap());
    });
    group.bench_function("verify_large_text", |b| {
        b.iter(|| layer.verify_bytes(text.as_bytes(), &packed).unwrap());
    });
    group.finish();
}

criterion_group!(benches, proved);
criterion_main!(benches);
