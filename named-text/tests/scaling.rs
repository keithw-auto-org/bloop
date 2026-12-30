//! Whether the work grows in proportion to the size of a text, for both kinds of text and for
//! different contents. This counts what the evaluator does, which is always the same, and
//! not the time.

use bloop::{Checker, Command, Layer, Runner, Term, encode};
use std::fmt::Write;

fn bits(text: &str) -> Vec<bool> {
    text.bytes().flat_map(|b| (0..8).map(move |i| b >> i & 1 == 1)).collect()
}

/// Some functions that call each other, with these names.
fn functions(count: usize, name: impl Fn(usize) -> String) -> String {
    let mut text = String::new();
    for n in 0..count {
        let [a, b] = [n * 7 / 9, n / 2].map(&name);
        let calls = if n == 0 { "v1 v0".into() } else { format!("(f.{a} v0 v1) 0.(f.{b} v1 e)") };
        writeln!(text, "define f.{} e {calls}", name(n)).unwrap();
    }
    text
}

fn words(n: usize) -> String {
    const WORDS: [&str; 10] = [
        "append", "reverse", "is_empty", "parse", "lookup", "state", "next", "length", "table", "count",
    ];
    [n % 10, n / 10 % 10, n / 100 % 10, n / 1000].map(|i| WORDS[i]).join("_")
}

/// Texts of a size, each with something that there is a lot of. Those that aren't valid are
/// also worth looking at, since they shouldn't take forever to be refused.
fn texts(size: usize) -> Vec<(&'static str, String)> {
    let many = |n: usize, part: &str| part.repeat(n);
    let string: String = (0..60 * size).map(|n| if n * n % 7 < 3 { '1' } else { '0' }).collect();
    vec![
        ("names that are numbers", functions(size, |n| n.to_string())),
        ("names that are words", functions(size, words)),
        ("names that start alike", functions(size, |n| format!("{}{n}", "the_same_for_all_".repeat(4)))),
        ("names that end alike", functions(size, |n| format!("{n}{}", "_the_same_for_all".repeat(4)))),
        ("one name used often", format!("define f.a e e e define f.b e {} e", many(4 * size, "f.a v0 ") + "e")),
        ("a long string", format!("define f.a {string} e e")),
        ("a long string and a variable", format!("define f.a e {string}.v0 e")),
        ("a deep term", format!("define f.a e e e define f.b e {}e{} e", many(4 * size, "(f.a "), many(4 * size, " v0)"))),
        ("one long name", format!("define f.{0} e e e define f.b f.{0} e e e e", many(20 * size, "long"))),
        ("a long path", format!("rewrite t.a e {}", many(60 * size, "SAB"))),
        ("a long comment", format!("define f.a e e e # {}\n", many(20 * size, "nothing at all "))),
        ("many comments", many(4 * size, "# nothing at all # or this\n")),
        ("many spaces", format!("define f.a{}e e e", many(60 * size, " \n\t"))),
        ("many statements", format!("rewrite t.a e B {}", many(4 * size, "qed t.a e e\n"))),
        ("names of nothing", functions(size, words).replace("define f.", "define f.x")),
        ("the same name again", many(4 * size, "define f.a e e e\n")),
        ("a mistake at the start", format!("defin {}", functions(size, words))),
        ("only words", many(20 * size, "nothing ")),
        ("only parentheses", many(60 * size, "(")),
        ("something else entirely", many(60 * size, "\0\u{ff}")),
    ]
}

/// The work for each function of a layer on what comes up for a text.
fn work(layer: Layer, definitions: &[Command], text: &str) -> Vec<(&'static str, u64)> {
    let mut all = Vec::new();
    let mut call = |name, f, x: &[bool]| {
        let mut bloop = Runner::new(definitions).unwrap();
        let before = bloop.work().total();
        let value = bloop.call(f, x.to_vec()).unwrap();
        all.push((name, bloop.work().total() - before));
        value
    };
    let tokens = call("tokenize", layer.tokenize, &bits(text));
    let program = call("parse", layer.parse, &tokens);
    call("print", layer.print, &program);
    call("well_formed", layer.well_formed, &program);
    call("canonicalize", layer.canonicalize, &program);
    let lowered = call("lower", layer.lower, &program);
    if bloop::is_program(&lowered) {
        call("lift", layer.lift, &lowered);
    }
    all
}

/// Whether some work, for sizes that double each time, grows faster than the size. What is
/// always the same doesn't count, so this looks at how much is added. That should be twice
/// as much each time, or a bit more if there's a logarithm. There can be a step once, for
/// example when something doesn't fit into some table any more. But if it's too much twice
/// in a row, it goes on like that.
fn grows_too_fast(work: [u64; 4]) -> bool {
    let added = [0, 1, 2].map(|i| work[i + 1].saturating_sub(work[i]));
    let is_too_much = |i: usize| 10 * added[i + 1] > 27 * added[i];
    is_too_much(0) && is_too_much(1) && added[2] > 10_000
}

type Texts = Vec<(&'static str, String)>;

/// Makes sure that the work for each function of a layer is in proportion to the size of a
/// text, for texts whose size doubles each time.
fn is_in_proportion(layer: Layer, definitions: &[Command], texts: [Texts; 4]) {
    let mut wrong = String::new();
    for i in 0..texts[0].len() {
        let what = texts[0][i].0;
        let length = texts[3][i].1.len() as u64;
        let all = texts.each_ref().map(|texts| work(layer, definitions, &texts[i].1));
        for (n, (name, most)) in all[3].iter().enumerate() {
            let work = all.each_ref().map(|all| all.get(n).map_or(0, |(_, work)| *work));
            // There shouldn't be much for each character either.
            if grows_too_fast(work) || *most > 120 * length + 40_000 {
                writeln!(wrong, "{name}, {what}: {work:?}, for {length} characters").unwrap();
            }
        }
    }
    assert!(wrong.is_empty(), "this is too much work:\n{wrong}");
}

const SIZES: [usize; 4] = [75, 150, 300, 600];

#[test]
fn named_text() {
    let definitions = bloop_named_text::definitions();
    is_in_proportion(bloop_named_text::LAYER, &definitions, SIZES.map(texts));
}

#[test]
fn raw_text() {
    // The same, as far as they are programs.
    let texts = SIZES.map(|size| {
        let raw = |(what, text): (&'static str, String)| {
            let program = bloop_named_text::parse(text.as_bytes()).ok()?;
            Some((what, bloop_raw_text::spell(&encode(&program)).unwrap()))
        };
        let mut texts: Vec<_> = texts(size).into_iter().filter_map(raw).collect();
        texts.push(("only words", "nothing ".repeat(20 * size)));
        texts
    });
    assert!(texts[0].len() > 10 && texts.iter().all(|t| t.len() == texts[0].len()));
    is_in_proportion(bloop_raw_text::LAYER, &bloop_raw_text::definitions(), texts);
}

/// Proofs of a size, each with something that there is a lot of.
fn proofs(size: usize) -> Vec<(&'static str, String)> {
    let append = "define f.append v1 0.f.append v0 v1 1.f.append v0 v1\n";
    let each = |line: &dyn Fn(usize) -> String| (0..size).map(line).collect::<String>();
    let ones = |n: usize| "1".repeat(n);
    let chain = |n: usize| format!("rewrite t.{} t.{n} B f.append@e\n", n + 1);
    vec![
        ("many definitions", functions(size, words)),
        ("many short calculations", append.to_string() + &each(&|n| {
            format!("rewrite t.{n} f.append {} v{n} B\nqed t.{n} f.append {0} v{n} {0}.v{n}\n", ones(n % 50 + 1))
        })),
        ("one long calculation", format!("{append}rewrite t.a f.append {} v0 B\n", ones(100 * size))),
        ("theorems that are all kept", append.to_string()
            + &each(&|n| format!("rewrite t.{n} f.append 0.v0 v{n} B\n"))
            + &each(&|n| format!("qed t.{n} f.append 0.v0 v{n} 0.f.append v0 v{n}\n"))),
        ("each theorem from the one before", format!("{append}rewrite t.0 f.append e {} B\n",
            "f.append e ".repeat(3) + "v0") + &each(&chain).replace(" B f.append@e", " B")),
        ("a deep term", format!("{append}rewrite t.a {}v0 B\n", "f.append 1 ".repeat(5 * size))),
        ("the same statement again", format!("{append}rewrite t.a f.append e v0 B\n")
            + &each(&|_| "qed t.a f.append e v0 v0\n".into())),
    ]
}

#[test]
fn checking_proofs() {
    let mut wrong = String::new();
    let work = |(what, text): (&'static str, String)| {
        let program = bloop_named_text::parse(text.as_bytes()).unwrap_or_else(|e| panic!("{what}: {e}"));
        let mut checker = Checker::new();
        program.iter().for_each(|c| checker.run(c).unwrap_or_else(|e| panic!("{what}: {e}")));
        (what, checker.work().total())
    };
    let all = [150, 300, 600, 1200].map(|n| proofs(n).into_iter().map(work).collect::<Vec<_>>());
    for (i, (what, _)) in all[0].iter().enumerate() {
        let work = all.each_ref().map(|all| all[i].1);
        if grows_too_fast(work) {
            writeln!(wrong, "{what}: {work:?}").unwrap();
        }
    }
    assert!(wrong.is_empty(), "this is too much work:\n{wrong}");
}

#[test]
fn work_that_is_out_of_proportion_shows() {
    // This goes over all that is left of a string for each of its bits.
    let (e, v0) = (Term::e, || Term::var(0));
    let call = |f, a, b| Term::call(f, a, b);
    let one = || Term::literal(vec![true]);
    let step = || call(0, call(1, v0(), Term::var(1)), one());
    let again = || call(0, call(1, v0(), v0()), call(2, v0(), e()));
    let slow = [
        Command::Define([e(), Term::var(1), Term::var(1)]),
        Command::Define([one(), step(), step()]),
        Command::Define([one(), again(), again()]),
    ];
    let layer = Layer {
        tokenize: 2, parse: 2, print: 2, well_formed: 2, canonicalize: 2, lower: 2, lift: 2,
    };
    let texts = [20, 40, 80, 160].map(|size| vec![("a text", "some text".repeat(size))]);
    let caught = std::panic::catch_unwind(|| is_in_proportion(layer, &slow, texts));
    assert!(caught.is_err());
}
