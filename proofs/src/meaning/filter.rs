//! What a program claims, said about its text, a line at a time:
//!
//! - a line that starts with `d`, for `define`, stays;
//! - a line that starts with `q`, for `qed`, becomes `qed t0` and then what it
//!   has from its second space on: the statement, without the theorem cited;
//! - any other line is left out.
//!
//! This file makes a Bloop function that does that to the text of any program. It
//! uses nothing of `MEANING` or the printer, and never looks at a program's bits. It
//! only does this for canonical text, whose lines all have what it looks for: of an
//! empty line, say, it takes the next one to be a part.

use bloop::{Command, Term};
use bloop_ascii::functions::APPEND;

const X: Term = Term::var(0);
const Q: Term = Term::var(1);
const E: Term = Term::e();

/// Where in a line the function is, between two characters.
#[derive(Clone, Copy, PartialEq)]
pub enum At {
    /// At its start.
    Start,
    /// In one that stays, or in the rest of a `qed`.
    Copy,
    /// In one that is left out.
    Drop,
    /// After the `q` of a `qed`, before the first space.
    Word,
    /// After that, before the second space.
    Cited,
}

use At::*;

/// What to give for a character, and where the next one is.
fn rule(at: At, c: Option<char>) -> (String, At) {
    // `None` is for any character that the rules don't mention.
    let same = || c.map_or(String::new(), String::from);
    match (at, c) {
        (Start, Some('d')) => (same(), Copy),
        (Start, Some('q')) => ("qed t0".into(), Word),
        (Start, _) => ("".into(), Drop),
        (Copy, Some('\n')) => (same(), Start),
        (Copy, _) => (same(), Copy),
        (Drop, Some('\n')) => ("".into(), Start),
        (Drop, _) => ("".into(), Drop),
        (Word, Some(' ')) => ("".into(), Cited),
        (Word, _) => ("".into(), Word),
        (Cited, Some(' ')) => (same(), Copy),
        (Cited, _) => ("".into(), Cited),
    }
}

/// The characters that the rules mention.
fn mentioned(at: At) -> &'static [char] {
    match at {
        Start => &['d', 'q'],
        Copy | Drop => &['\n'],
        Word | Cited => &[' '],
    }
}

const PLACES: [At; 5] = [Start, Copy, Drop, Word, Cited];

/// The number of bits in a state.
const WIDTH: usize = 7;

/// The state between two characters.
pub fn between(at: At) -> String {
    code(PLACES.iter().position(|place| *place == at).unwrap())
}

fn code(n: usize) -> String {
    format!("{n:0WIDTH$b}")
}

fn bits(text: &str) -> String {
    let bit = |b: u8, i: u8| if b >> i & 1 == 1 { '1' } else { '0' };
    text.bytes().flat_map(|b| (0..8).map(move |i| bit(b, i))).collect()
}

/// What to give for the next bit in a state, and the next state.
struct Row {
    state: usize,
    bit: char,
    give: String,
    next: usize,
}

/// The rules, a bit at a time. Within a character, a state is the bits so far
/// while they may be those of one that is mentioned, and then only how many.
fn rows() -> Vec<Row> {
    let mut states: Vec<(At, Result<String, usize>)> =
        PLACES.map(|at| (at, Ok(String::new()))).into();
    let mut rows = Vec::new();
    let mut state = 0;
    while state < states.len() {
        let (at, read) = states[state].clone();
        for bit in ['0', '1'] {
            let read = match &read {
                Ok(read) => {
                    let read = format!("{read}{bit}");
                    let may_be = |c: &char| bits(&c.to_string()).starts_with(&read);
                    let count = read.len();
                    if mentioned(at).iter().any(may_be) { Ok(read) } else { Err(count) }
                }
                Err(count) => Err(count + 1),
            };
            let count = read.as_ref().map_or_else(|count| *count, String::len);
            // What is copied is given at once. The rest waits for all eight bits.
            let copied = if at == Copy { bit.to_string() } else { String::new() };
            let (give, next) = if count < 8 {
                (copied, (at, read))
            } else {
                let c = mentioned(at).iter().find(|c| Ok(bits(&c.to_string())) == read);
                let (text, next) = rule(at, c.copied());
                (if at == Copy { copied } else { bits(&text) }, (next, Ok(String::new())))
            };
            let next = states.iter().position(|s| *s == next).unwrap_or_else(|| {
                states.push(next);
                states.len() - 1
            });
            rows.push(Row { state, bit, give, next });
        }
        state += 1;
    }
    assert!(states.len() <= 1 << WIDTH, "the states need longer codes");
    rows
}

fn define(program: &mut Vec<Command>, bodies: [Term; 3]) -> u32 {
    program.push(Command::Define(bodies));
    let defines = program.iter().filter(|cmd| matches!(cmd, Command::Define(_)));
    u32::try_from(defines.count() - 1).unwrap()
}

/// Defines a function that looks up a bit and then a state.
fn table(
    program: &mut Vec<Command>,
    rows: &[Row],
    prefix: &str,
    what: &dyn Fn(&Row) -> Term,
) -> Term {
    let key = |row: &Row| format!("{}{}", row.bit, code(row.state));
    if prefix.len() == 1 + WIDTH {
        return rows.iter().find(|row| key(row) == prefix).map_or(E, what);
    }
    if !rows.iter().any(|row| key(row).starts_with(prefix)) {
        return E;
    }
    let [zero, one] = ["0", "1"].map(|b| table(program, rows, &format!("{prefix}{b}"), what));
    Term::call(define(program, [E, zero, one]), X, E)
}

/// Adds the function's definitions to a program, and gives the numbers of the
/// one that takes a text and a state, and the one that only takes a text.
pub fn append_to(program: &mut Vec<Command>) -> [u32; 2] {
    let literal = |s: &str| Term::literal(s.bytes().map(|b| b == b'1').collect());
    let rows = rows();
    let give = table(program, &rows, "", &|row| literal(&row.give));
    let next = table(program, &rows, "", &|row| literal(&code(row.next)));
    let of = |t: &Term, x: Term| match &t.tail {
        bloop::Tail::Call(f, ..) => Term::call(*f, x, E),
        _ => unreachable!("a table is a call"),
    };
    let f = define(program, [E, E, E]);
    program.pop();
    let step = |b: bool| {
        let read = Q.after([b]);
        let rest = Term::call(f, X, of(&next, read.clone()));
        Term::call(APPEND, of(&give, read), rest)
    };
    let from = define(program, [E, step(false), step(true)]);
    let start = literal(&between(Start));
    let run = |t: Term| Term::call(from, t, start.clone());
    let whole = define(program, [run(E), run(X.after([false])), run(X.after([true]))]);
    [from, whole]
}
