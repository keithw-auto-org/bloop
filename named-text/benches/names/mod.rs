//! Names like those that people choose.

/// The same text with names that are made of words, like those that people choose.
pub fn with_words(text: &str) -> String {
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
