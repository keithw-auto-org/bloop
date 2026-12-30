//! How long it takes to read named text of growing length. It should be in proportion.

use bloop::{Runner, read_text};
use bloop_named_text::{LAYER, definitions, to_text};
use criterion::{Criterion, Throughput, criterion_group, criterion_main};

/// The same text with names that are made of words, like those that people choose.
fn with_words(text: &str) -> String {
    const WORDS: [&str; 22] = [
        "append", "reverse", "is_empty", "parse", "print", "lookup", "state", "next", "length",
        "number", "decimal", "insert", "remove", "first", "last", "term", "bits", "table", "filter",
        "merge", "sorted", "count",
    ];
    let name = |n: usize| {
        let words = [n % 22, n / 22 % 22, n / 484 % 22].map(|i| WORDS[i]);
        words[..if n < 484 { 2 } else { 3 }].join("_")
    };
    let renamed = |word: &str| {
        let Some(start) = word.find("f.") else { return word.to_string() };
        let (before, number) = word.split_at(start + 2);
        format!("{before}{}", name(number.parse().unwrap()))
    };
    text.split(' ').map(renamed).collect::<Vec<_>>().join(" ")
}

fn read(c: &mut Criterion) {
    let mut group = c.benchmark_group("read");
    group.sample_size(10);
    // The functions of raw text, again and again. Each time, they have other names.
    let functions = bloop_raw_text::definitions();
    for times in [1, 2, 4] {
        let numbers = to_text(&vec![functions.clone(); times].concat()).unwrap();
        let words = with_words(&numbers);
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
