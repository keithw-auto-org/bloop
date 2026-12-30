//! Reads the same programs as raw text and as named text, and shows how much time and memory
//! that takes. This prints a table:
//!
//! ```sh
//! cargo bench -p bloop-named-text --bench compare
//! ```
//!
//! What is measured is `read_text`: everything between having the bytes of a text and having
//! the Bloop program that it says. That is setting up the layer's functions, running `tokenize`,
//! `parse`, `print`, `well_formed` and `lower`, and comparing the words. Checking the program's
//! proofs isn't in it.
//!
//! The memory is the most that was in use at once, as the program asked for it, not counting the
//! text. The time is the best of a few runs.
//!
//! With `SAVE_TO=DIRECTORY`, this also writes the texts to files, to try the commands on.

#[path = "../../raw-text/benches/peak/mod.rs"]
mod peak;
mod names;

use bloop::{Command, Layer, Runner, encode, read_text};
use std::time::Instant;

fn main() {
    // The functions of raw text, one or more times. `cargo test` only does the first.
    let functions = bloop_raw_text::definitions();
    let is_test = !std::env::args().any(|arg| arg == "--bench");
    println!("functions  text                    size      time    memory  per byte");
    for times in if is_test { vec![1] } else { vec![1, 4, 16] } {
        let program = vec![functions.clone(); times].concat();
        let raw = bloop_raw_text::spell(&encode(&program)).unwrap();
        let numbers = bloop_named_text::to_text(&program).unwrap();
        let words = names::with_words(&numbers);
        let (raw_text, named_text) = (bloop_raw_text::definitions(), bloop_named_text::definitions());
        for (name, layer, own, text) in [
            ("raw", bloop_raw_text::LAYER, &raw_text, raw),
            ("named, numbers", bloop_named_text::LAYER, &named_text, numbers),
            ("named, words", bloop_named_text::LAYER, &named_text, words),
        ] {
            if let Some(directory) = std::env::var_os("SAVE_TO") {
                let file = format!("{}-{}.bloop", name.replace(", ", "-"), program.len());
                std::fs::write(std::path::Path::new(&directory).join(file), &text).unwrap();
            }
            let (time, memory) = measure(layer, own, text.as_bytes(), if is_test { 1 } else { 3 });
            println!(
                "{:>9}  {name:<18} {:>6} KB  {:>5} ms  {:>5.1} MB  {:>8}",
                program.len(), text.len() / 1000, time, memory as f64 / 1e6, memory / text.len(),
            );
        }
    }
}

fn measure(layer: Layer, functions: &[Command], text: &[u8], runs: usize) -> (u128, usize) {
    let read = || {
        let mut bloop = Runner::new(functions).unwrap();
        read_text(&mut bloop, layer, text).unwrap()
    };
    let memory = peak::of(|| drop(read()));
    let times = (0..runs).map(|_| {
        let start = Instant::now();
        read();
        start.elapsed().as_millis()
    });
    (times.min().unwrap(), memory)
}
