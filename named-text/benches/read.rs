//! How long it takes to read named text of growing length. It should be in proportion.

mod names;

use bloop::{Runner, read_text};
use bloop_named_text::{LAYER, definitions, to_text};
use criterion::{Criterion, Throughput, criterion_group, criterion_main};

fn read(c: &mut Criterion) {
    let mut group = c.benchmark_group("read");
    group.sample_size(10);
    // The functions of raw text, again and again. Each time, they have other names.
    let functions = bloop_raw_text::definitions();
    for times in [1, 2, 4] {
        let numbers = to_text(&vec![functions.clone(); times].concat()).unwrap();
        let words = names::with_words(&numbers);
        for (names, text) in [("numbers", numbers), ("words", words)] {
            group.throughput(Throughput::Bytes(text.len() as u64));
            group.bench_function(format!("{}_{names}", times * functions.len()), |b| {
                b.iter(|| {
                    let mut bloop = Runner::new(&definitions()).unwrap();
                    read_text(&mut bloop, LAYER, text.as_bytes()).unwrap()
                });
            });
        }
    }
    group.finish();
}

criterion_group!(benches, read);
criterion_main!(benches);
