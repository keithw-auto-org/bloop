//! The programs the benchmarks check or print, each as its encoded bits, so
//! that only that is measured, from decoding on.

use bloop::{Command, Eqn, Fact, Step, Term};
use bloop_ascii::{PRINTER, functions::DECIMAL, parse, print_proof};
use std::fmt::Write;

pub struct Workload {
    pub name: &'static str,
    pub program: Vec<bool>,
    /// Whether it should be accepted, as a proof to check or as a program to print.
    pub should_succeed: bool,
}

const REVERSE_TWICE: &str = include_str!("../../tests/examples/reverse_twice.txt");

/// Programs to check.
pub fn checks() -> Vec<Workload> {
    // To need more calls at once than the evaluator has room for at first, it takes this
    // many bits. That needs too much memory for each time that the tests are run.
    let bits = if std::env::args().any(|arg| arg == "--bench") { 5_000_000 } else { 200_000 };
    [
        // A small hand-written proof: the cost of getting started.
        ("small_proof", encode(REVERSE_TWICE)),
        // One large normalization: the printer run on a program's bits.
        ("print_proof_small", proof_of(REVERSE_TWICE)),
        ("print_proof_printer", proof_of(PRINTER)),
        // Many small normalizations over a library, with and without repeats.
        ("distinct_rewrites", rewrites(2000, 2000)),
        ("repeated_rewrites", rewrites(2000, 100)),
        // Generated proofs that unfold one call per command: at the top of the
        // term, and deep inside it, as when stepping a machine's large state.
        ("long_chain", chain(1000, 0)),
        ("deep_chain", chain(1000, 500)),
        // Work that takes exponential time if it isn't avoided: evaluating an
        // argument that isn't needed, and a shared one once for each use.
        ("unused_argument", encode(UNUSED_ARGUMENT)),
        ("shared_call", encode(SHARED_CALL)),
        ("shared_term_x10", shared_by_rewrites(bits, 10, false)),
        ("shared_call_x1", shared_by_rewrites(bits, 1, true)),
        ("shared_call_x2", shared_by_rewrites(bits, 2, true)),
        ("shared_call_x10", shared_by_rewrites(bits, 10, true)),
    ]
    .map(|(name, program)| Workload { name, program, should_succeed: true })
    .into()
}

/// Programs to print in canonical ASCII. The second is about four times the
/// size of the first, to show how the cost of printing grows. The third is the
/// same with a stray bit at the end, for which printing fails.
pub fn prints() -> Vec<Workload> {
    let malformed = [rewrites(2000, 2000), vec![true]].concat();
    [
        ("print_500_rewrites", rewrites(500, 500), true),
        ("print_2000_rewrites", rewrites(2000, 2000), true),
        ("print_malformed_end", malformed, false),
    ]
    .map(|(name, program, should_succeed)| Workload { name, program, should_succeed })
    .into()
}

/// `f1 0 p` is e, but `f1 1 p` needs p, so that a careless evaluator could
/// evaluate p for both. `f2 x p` takes 2^n steps for n bits.
const UNUSED_ARGUMENT: &str = "\
define 1 e e
define e e f0 v1 f1 v0 v1
define v1 f2 v0 f2 v0 v1 f2 v0 f2 v0 v1
rewrite f1 11111111 1 B
rewrite f1 11111111 0 B
rewrite f1 1111111111111111 1 B
rewrite f1 1111111111111111 0 B
rewrite f1 0 f2 0000000000000000000000000000000000000000 e B
qed t4 f1 0 f2 0000000000000000000000000000000000000000 e e
";

/// A large program, to find what it claims.
pub fn large() -> Vec<Command> {
    bloop::decode(&rewrites(2000, 2000)).unwrap()
}

/// Many statements, and a program that proves them in the opposite order.
pub fn many_claims(count: u32) -> [Vec<Command>; 2] {
    let state = |theorem, x| Command::Qed(Eqn::Thm(theorem), Term::var(x), Term::var(x));
    let claims = (0..count).map(|x| state(0, x)).collect();
    let prove = |x| {
        let fact = Fact::Term(Term::var(x));
        [Command::Rewrite(fact, vec![Step::B], None), state(count - 1 - x, x)]
    };
    [claims, (0..count).rev().flat_map(prove).collect()]
}

/// Over eight bits, f2 uses the value of one recursive call twice.
const SHARED_CALL: &str = "\
define v1 v1 v1
define f0 v1 v1 e e
define e f2 v0 f0 v0 e f1 e f2 v0 f0 v0 e
rewrite f2 00000001 1 B
rewrite f2 00000001 0 B
rewrite f2 00000001 11 B
rewrite f2 0000000100000001000000010000000100000001000000010000000100000001\
0000000100000001000000010000000100000001000000010000000100000001\
0000000100000001000000010000000100000001000000010000000100000001\
0000000100000001000000010000000100000001000000010000000100000001 e B
";

/// Texts to parse. For a small one, most of the time goes to starting up.
pub fn parses() -> Vec<(&'static str, String)> {
    let small = encode(REVERSE_TWICE);
    [
        ("parse_small_proof", small),
        ("parse_500_rewrites", rewrites(500, 500)),
        ("parse_2000_rewrites", rewrites(2000, 2000)),
    ]
        .map(|(name, program)| (name, bloop_ascii::spell(&program).unwrap()))
        .into()
}

/// Lines that look like they have a number with 20,000 digits. With the same digit
/// each time, much of the arithmetic would be the same, so one has random ones.
pub fn long_numbers() -> [(&'static str, String); 2] {
    let line = |digits: String| format!("define v{digits} e e\n");
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut digit = |_| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        char::from(b'1' + (seed % 9) as u8)
    };
    let random = (0..20_000).map(&mut digit).collect();
    [("same_digits", line("9".repeat(20_000))), ("random_digits", line(random))]
}

/// Rewrites that all need the value of the same call, which goes over this many bits. That
/// should be worked out once, not for each of them.
///
/// The call can be in each rewrite's own term, or only come up inside a function that each
/// calls with something else. The evaluator remembers these two in different ways.
fn shared_by_rewrites(bits: usize, count: usize, in_function: bool) -> Vec<bool> {
    let (e, one) = (Term::e, || Term::literal(vec![true]));
    let call = |f, a, b| Term::call(f, a, b);
    let (and, over, long, outer) = (0, 1, 2, 3);
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let random = std::iter::repeat_with(|| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed & 1 == 1
    });
    let step = || call(and, call(over, Term::var(0), e()), one());
    let shared = |x: Term, then| call(and, call(over, x, e()), then);
    let mut program = vec![
        Command::Define([e(), Term::var(1), Term::var(1)]),
        Command::Define([one(), step(), step()]),
        Command::Define([Term::literal(random.take(bits).collect()), e(), e()]),
        Command::Define([e(), shared(Term::var(0), Term::var(1)), shared(Term::var(0), Term::var(1))]),
        // Nothing calls this. But it has the shared call in it, so that isn't cleaned up.
        Command::Define([call(over, call(long, e(), e()), e()), e(), e()]),
    ];
    program.extend((0..count).map(|n| {
        let (long, own) = (call(long, e(), e()), Term::literal(vec![true; n]));
        let term = if in_function { call(outer, long, own) } else { shared(long, own) };
        Command::Rewrite(Fact::Term(term), vec![Step::B], None)
    }));
    bloop::encode(&program)
}

fn encode(text: &str) -> Vec<bool> {
    bloop::encode(&parse(text).unwrap())
}

/// The proof that `text` is what the Bloop printer prints for its program.
fn proof_of(text: &str) -> Vec<bool> {
    print_proof(&encode(text), text.as_bytes()).unwrap()
}

/// `n` proofs that a numeral prints in decimal as it should, for numbers below `distinct`.
fn rewrites(n: u32, distinct: u32) -> Vec<bool> {
    let mut src = PRINTER.to_string();
    for i in 0..n {
        let (numeral, printed) = (numeral(i % distinct), ascii(&(i % distinct).to_string()));
        writeln!(src, "rewrite f{DECIMAL} {numeral} e B").unwrap();
        writeln!(src, "qed t{i} f{DECIMAL} {numeral} e {printed}").unwrap();
    }
    encode(&src)
}

/// A proof that appending `n` bits to `v0` puts them in front of it, inside
/// `depth` calls that can't unfold. Each command unfolds one call in the
/// theorem before.
fn chain(n: usize, depth: usize) -> Vec<bool> {
    let bits: String = (0..n).map(|i| if i % 3 == 0 { '1' } else { '0' }).collect();
    let mut src = "define v1 0.f0 v0 v1 1.f0 v0 v1\n".to_string();
    let (around, down) = ("f0 v1 ".repeat(depth), "B".repeat(depth));
    let mut fact = format!("{around}f0 {bits} v0");
    for (i, case) in bits.chars().chain(['e']).enumerate() {
        writeln!(src, "rewrite {fact} B{down}{} f0@{case}", "S".repeat(i)).unwrap();
        fact = format!("t{i}");
    }
    writeln!(src, "qed {fact} {around}f0 {bits} v0 {around}{bits}.v0").unwrap();
    encode(&src)
}

/// The numeral for `n`: binary, least significant bit first, no trailing zeros.
fn numeral(n: u32) -> String {
    match n {
        0 => "e".into(),
        _ => format!("{n:b}").chars().rev().collect(),
    }
}

/// ASCII text as a literal: each byte's bits, least significant first.
fn ascii(text: &str) -> String {
    text.bytes().flat_map(|b| format!("{b:08b}").chars().rev().collect::<Vec<_>>()).collect()
}
