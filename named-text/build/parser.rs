//! The generator for `tokenize`, which defines what is ignored in named text, and for the
//! parser, which is only a guess that is checked.

use crate::decimal::*;
use crate::define::*;
use crate::names::{
    CLOSE, END_OF_NAME, FIRST_BIT, GIVEN_FUNCTION, GIVEN_THEOREM, Helpers, OPEN, USED_FUNCTION,
    USED_THEOREM, after_code, bits, or,
};
use crate::symbols::{MISTAKE, PARSER, WIDTH, code, symbol};
use bloop::Term;

fn one(f: u32, x: Term) -> Term {
    call(f, x, E)
}

/// What to put out, and the next state.
type Step = (Term, Term);

/// Where `tokenize` is: between words, in one, or in a comment.
const BETWEEN: &str = "00";
const WORD: &str = "01";
const COMMENT: &str = "10";

/// What `tokenize` does with a character. `plain` says which are printable ASCII.
fn token(plain: u32, state: &str, c: Option<u8>) -> Step {
    // The end of a word, if this is in one.
    let end = if state == WORD { ascii(" ") } else { String::new() };
    let to = |state| lit(state, E);
    match c {
        Some(b'\n') if state == COMMENT => (E, to(BETWEEN)),
        Some(_) if state == COMMENT => (E, to(COMMENT)),
        // Only plain characters in a comment. Any other is kept, so that it's no valid text.
        None if state == COMMENT => {
            let ok = || one(plain, V1);
            (and(not(ok()), V1), or(and(ok(), to(COMMENT)), and(not(ok()), to(WORD))))
        }
        Some(b'#') => (lit(&end, E), to(COMMENT)),
        Some(b' ' | b'\t' | b'\n') => (lit(&end, E), to(BETWEEN)),
        Some(b'(' | b')') => (lit(&end, append(V1, lit(&ascii(" "), E))), to(BETWEEN)),
        _ => (V1, to(WORD)),
    }
}

fn stack(names: &[&str]) -> String {
    names.iter().map(|name| code(PARSER, name)).collect()
}

/// Reads a word that starts with this character where a term can start. `out` is what has
/// to come before it.
fn term(out: &str, c: u8) -> Step {
    let go = |bits: &str, names: &[&str]| (lit(&format!("{out}{bits}"), E), lit(&stack(names), V0));
    match c {
        b'(' => go(OPEN, &["Space", "Term", "Close"]),
        b'e' => go("0000", &["Space"]),
        b'v' => (lit(&format!("{out}0100"), E), lit(&format!("{}0", stack(&["Digits"])), V0)),
        b'f' => go(&format!("0101{USED_FUNCTION}"), &["Space", "Name", "Term", "Term"]),
        b'0' => go("000100", &["Rest"]),
        b'1' => go("000101", &["Rest"]),
        _ => (E, lit(MISTAKE, E)),
    }
}

/// Reads the first character of a command, where `below` is what is below the stack's top.
fn command(out: &str, c: u8, below: Term) -> Step {
    let go = |bits: &str, names: &[&str]| {
        (lit(&format!("{out}{bits}"), E), lit(&stack(names), below.clone()))
    };
    match c {
        b'd' => go("0000", &["Keyword", "GivenF", "Term", "Term", "Term", "Cmd"]),
        b'r' => go("0001", &["Keyword", "GivenT", "Fact", "Path", "How", "Cmd"]),
        b'i' => go("0100", &["Keyword", "GivenT", "Function", "Term", "Term", "Fact", "Fact", "Fact", "Cmd"]),
        b'q' => go("0101", &["Keyword", "Eqn", "Term", "Term", "Cmd"]),
        _ => (E, lit(MISTAKE, E)),
    }
}

/// Reads the first character of an equation.
fn equation(out: &str, c: u8) -> Step {
    let go = |bits: String, names: &[&str]| (lit(&bits, E), lit(&stack(names), V0));
    match c {
        b't' => go(format!("{out}01{USED_THEOREM}"), &["Space", "Name"]),
        b'f' => go(format!("{out}00{USED_FUNCTION}"), &["Space", "NameAt", "Case"]),
        _ => (E, lit(MISTAKE, E)),
    }
}

/// What the parser does with a character.
fn step(h: &Helpers, items: u32, at: &str, c: Option<u8>) -> Step {
    let c = c.unwrap_or(0);
    let go = |bits: &str, names: &[&str]| (lit(bits, E), lit(&stack(names), V0));
    // A name or number so far is below what is on top: an index code, the last bit first.
    let keep = |at: &str, bits: Term| {
        let pairs = one(CODE, call(REVAPP, bits, E));
        (E, lit(&stack(&[at]), append(pairs, V0)))
    };
    let (read, rest) = (|| call(UNPAIR, V0, E), || after_code(V0));
    // The end of a name that may have been either. `before` comes before it, and `then` after.
    let end = |before: &str, then: &[&str]| {
        let name = one(h.characters, call(REVAPP, read(), E));
        let item = append(name, lit(END_OF_NAME, E));
        (lit(&format!("{before}{USED_FUNCTION}"), item), lit(&stack(then), rest()))
    };
    match (at, c) {
        ("Cmd", _) => command("", c, V0),
        ("Keyword", b' ') | ("Space", _) => go("", &[]),
        ("Keyword", _) => go("", &["Keyword"]),
        ("GivenF", _) => go(GIVEN_FUNCTION, &["Space", "Name"]),
        ("GivenT", _) => go(GIVEN_THEOREM, &["Space", "Name"]),
        // A space without an `@` before it is a mistake. This way, it shows right there.
        ("Name" | "NameAt", b' ') | ("NameAt", b'@') => go(END_OF_NAME, &[]),
        ("Name" | "NameAt", _) => (lit("100", V1), lit(&stack(&[at]), V0)),
        ("Term", _) => term("", c),
        ("Rest", b'0') => go("000100", &["Rest"]),
        ("Rest", b'1') => go("000101", &["Rest"]),
        ("Rest", b' ') => go("0000", &[]),
        ("Rest", b'.') | ("Dot", b' ') => go("", &["Dot"]),
        ("Dot", b'(' | b'v' | b'f') => term("", c),
        ("Close", b')') => go(CLOSE, &["Space"]),
        ("Digits", b'0'..=b'9') => {
            keep("Digits", lit(&format!("0{}", "1".repeat((c - b'0').into())), E))
        }
        ("Digits", b' ') => {
            let value = call(VALUE, read(), lit(&"1".repeat(32), E));
            (one(items, value), rest())
        }
        ("Function", b'f') => go(USED_FUNCTION, &["Space", "Name"]),
        ("Either0", _) => (E, lit(&format!("{}0", stack(&["Either"])), V0)),
        ("Either", b' ') => end("000101", &["Term", "Term"]),
        ("Either", b'@') => end("0100", &["Case"]),
        ("Either", _) => keep(at, V1),
        ("Fact", b'f') => go("", &["Either0"]),
        ("Fact", b't') => equation("01", c),
        ("Fact", _) => term("00", c),
        ("Eqn", _) => equation("", c),
        ("Case", b'e') => go("00", &["Space"]),
        ("Case", b'0') => go("0100", &["Space"]),
        ("Case", b'1') => go("0101", &["Space"]),
        ("Path", b'S') => go("0001", &["Path"]),
        ("Path", b'A') => go("0100", &["Path"]),
        ("Path", b'B') => go("0101", &["Path"]),
        ("Path", b' ') => go("0000", &[]),
        ("How", b'f' | b't') => equation("00", c),
        // The next command starts here, without an equation for the rewrite.
        ("How", _) => {
            // `Cmd` is right below.
            let below = (0..WIDTH).fold(V0, |t, _| one(TAIL, t));
            command("01", c, below)
        }
        _ => (E, lit(MISTAKE, E)),
    }
}

/// Adds `tokenize` and the parser, and gives the numbers of the functions with names.
pub fn generate(d: &mut Defs, h: &Helpers) -> Vec<(&'static str, u32)> {
    let plain = d.table(8, E, |key| {
        let c = (0..8).fold(0, |n, i| n | u8::from(key.as_bytes()[i] == b'1') << i);
        if (b' '..=b'~').contains(&c) { lit("1", E) } else { E }
    });
    let tokens = h.by_characters(
        d, 2, |state, c| token(plain, state, c),
        |state| if state == WORD { lit(&ascii(" "), E) } else { E },
    );
    let tokenize = d.unary(|x| call(tokens, x, lit(&format!("{FIRST_BIT}{BETWEEN}"), E)));

    // The items for an index with these bits.
    let items = d.define_rec(|n| {
        [bits("0", E), bits("10", one(n, V0)), bits("11", one(n, V0))]
    });
    let read = h.by_characters(
        d, WIDTH,
        |at, c| {
            let at = symbol(PARSER, at);
            at.map_or_else(|| (E, lit(MISTAKE, E)), |at| step(h, items, at, c))
        },
        // A last rewrite without an equation still has to say so.
        |at| if symbol(PARSER, at) == Some("How") { bits("1", E) } else { E },
    );

    // parse: what the tokens are for, if they are for a program.
    let parse = d.unary(|x| call(read, x, lit(&format!("{FIRST_BIT}{}", code(PARSER, "Cmd")), E)));
    vec![("NAMED_TOKENIZE", tokenize), ("NAMED_READ", read), ("NAMED_PARSE", parse)]
}
