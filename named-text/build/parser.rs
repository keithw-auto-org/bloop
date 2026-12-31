//! The generator for `tokenize`, which defines what is ignored in named text, and for the
//! parser, which is only a guess that is checked.

use crate::decimal::*;
use crate::define::*;
use crate::helpers::*;
use crate::marks::Marks;
use crate::names::END;
use crate::symbols::marks::{BIT_0, BIT_1, CALL, END as END_MARK, EQUATION, THEOREM};
use crate::symbols::{MISTAKE, PARSER, WIDTH, code, symbol};
use bloop::Term;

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
        // Only plain characters in a comment. Any other is kept, so that it's no valid text. The
        // special ones aren't all plain: the bytes for marks are none that a text can have.
        Some(c) if state == COMMENT && !(b' '..=b'~').contains(&c) && c != b'\t' => (V1, to(WORD)),
        Some(_) if state == COMMENT => (E, to(COMMENT)),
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

/// These on the stack, each without data.
fn stack(names: &[&str]) -> String {
    names.iter().map(|name| code(PARSER, name) + "0").collect()
}

/// Puts out `bits`, and has `names` on the stack instead of what is on top.
fn go(bits: &str, names: &[&str]) -> Step {
    let next = match names.split_last() {
        // The 0 after what was on top is that of the last one now.
        Some((last, first)) => lit(&(stack(first) + &code(PARSER, last)), V0),
        None => one(TAIL, V0),
    };
    (lit(bits, E), next)
}

fn mistake() -> Step {
    (E, lit(MISTAKE, E))
}

/// Reads what starts with this character where a term can start.
fn term(out: &str, c: u8) -> Step {
    let bits = |bits: &str| format!("{out}{bits}");
    match c {
        b'(' => go(&bits("111"), &["Space", "Call", "Term", "Term", "Close"]),
        CALL => go(&bits("110"), &["Bits", "Space", "Term", "Term"]),
        b'e' => go(&bits("00"), &["Space"]),
        // After this comes the mark for its number.
        b'v' => go(&bits("10"), &["Space", "Bits", "Space"]),
        b'0' => go(&bits("010"), &["Rest"]),
        b'1' => go(&bits("011"), &["Rest"]),
        _ => mistake(),
    }
}

/// Reads the first character of a command.
fn command(c: u8) -> Option<(&'static str, &'static [&'static str])> {
    Some(match c {
        b'd' => ("00", &["Keyword", "Given", "Term", "Term", "Term", "Cmd"]),
        b'r' => ("01", &["Keyword", "Given", "Fact", "Path", "How", "Cmd"]),
        b'i' => ("10", &["Keyword", "Given", "Call", "Term", "Term", "Fact", "Fact", "Fact", "Cmd"]),
        b'q' => ("11", &["Keyword", "Eqn", "Term", "Term", "Cmd"]),
        _ => return None,
    })
}

/// Reads the mark for an equation.
fn equation(out: &str, c: u8) -> Step {
    match c {
        THEOREM => go(&format!("{out}1"), &["Bits", "Space"]),
        EQUATION => go(&format!("{out}0"), &["Bits", "Case"]),
        _ => mistake(),
    }
}

/// What the parser does with a character of a text that has marks for names and numbers.
fn step(at: &str, c: Option<u8>) -> Step {
    let c = c.unwrap_or(0);
    match (at, c) {
        ("Cmd", _) => command(c).map_or_else(mistake, |(bits, next)| go(bits, next)),
        ("Keyword" | "Given", b' ') | ("Space", _) => go("", &[]),
        ("Keyword" | "Given", _) => go("", &[at]),
        ("Term", _) => term("", c),
        ("Rest", b'0') => go("010", &["Rest"]),
        ("Rest", b'1') => go("011", &["Rest"]),
        ("Rest", b' ') => go("00", &[]),
        ("Rest", b'.') | ("Dot", b' ') => go("", &["Dot"]),
        ("Dot", b'(' | b'v' | CALL) => term("", c),
        ("Call", CALL) => go("", &["Bits", "Space"]),
        ("Close", b')') => go("", &["Space"]),
        ("Bits", BIT_0) => go("10", &["Bits"]),
        ("Bits", BIT_1) => go("11", &["Bits"]),
        ("Bits", END_MARK) => go("0", &[]),
        ("Fact", EQUATION | THEOREM) => equation("1", c),
        ("Fact", _) => term("0", c),
        ("Eqn", _) => equation("", c),
        ("Case", b'@') => go("", &["Case"]),
        ("Case", b'e') => go("0", &["Space"]),
        ("Case", b'0') => go("10", &["Space"]),
        ("Case", b'1') => go("11", &["Space"]),
        ("Path", b'S') => go("01", &["Path"]),
        ("Path", b'A') => go("10", &["Path"]),
        ("Path", b'B') => go("11", &["Path"]),
        ("Path", b' ') => go("00", &[]),
        ("How", EQUATION | THEOREM) => equation("0", c),
        // The next command starts here, without an equation for the rewrite. `Cmd` is right
        // below, so it's there already.
        ("How", _) => command(c).map_or_else(mistake, |(bits, next)| {
            let next = &next[..next.len() - 1];
            (lit(&format!("1{bits}"), E), lit(&stack(next), one(TAIL, V0)))
        }),
        _ => mistake(),
    }
}

/// Where the function is that collects the names: at the start of a word, in one that doesn't
/// matter, in bits, in a keyword that has a name after it, before the two characters that a name starts
/// with, and in the rest of it.
const AT_WORD: &str = "000";
const OTHER: &str = "001";
const KEYWORD: &str = "010";
const BEFORE: &str = "011";
const DOT: &str = "100";
const NAME: &str = "101";
const BITS: &str = "110";

/// Adds `tokenize` and the parser, and gives the numbers of the functions with names.
pub fn generate(
    d: &mut Defs, h: &Helpers, marks: &Marks,
) -> Vec<(&'static str, u32)> {
    let plain = d.table(8, E, |key| {
        let c = (0..8).fold(0, |n, i| n | u8::from(key.as_bytes()[i] == b'1') << i);
        if (b' '..=b'~').contains(&c) { lit("1", E) } else { E }
    });
    let tokens = h.by_characters(
        d, 2, |state, c| token(plain, state, c),
        |state| if state == WORD { lit(&ascii(" "), E) } else { E },
    );
    let tokenize = d.unary(|x| call(tokens, x, lit(&format!("{FIRST_BIT}{BETWEEN}"), E)));

    // The names that are given in some tokens. The dot in a name is left out.
    let group = || lit("1", call(h.take, V1, lit(&"1".repeat(7), E)));
    let given = h.by_characters(d, 3, |state, c| {
        let to = |out: Term, state| (out, lit(state, E));
        match (state, c.unwrap_or(0)) {
            (AT_WORD, b'd' | b'r' | b'i') => to(E, KEYWORD),
            // What comes after bits and a dot is like a word.
            (AT_WORD | OTHER | BITS, b' ') | (BITS, b'.') => to(E, AT_WORD),
            (AT_WORD | BITS, b'0' | b'1') => to(E, BITS),
            (AT_WORD | OTHER | BITS, _) => to(E, OTHER),
            (KEYWORD, b' ') => to(E, BEFORE),
            (KEYWORD, _) => to(E, KEYWORD),
            (BEFORE, _) => to(group(), DOT),
            (DOT, _) => to(E, NAME),
            (NAME, b' ') => to(lit("00000000", E), AT_WORD),
            (NAME, _) => to(group(), NAME),
            _ => to(E, OTHER),
        }
    }, |_| E);
    let given_from = given;
    let given = |x: Term| call(given_from, x, lit(&format!("{FIRST_BIT}{AT_WORD}"), E));

    let read = h.by_characters(
        d, WIDTH,
        |at, c| symbol(PARSER, at).map_or_else(mistake, |at| step(at, c)),
        // A last rewrite without an equation still has to say so.
        |at| if symbol(PARSER, at) == Some("How") { lit("1", E) } else { E },
    );
    // parse: what the tokens are for, if they are for a program. x is that after a 1, and p the
    // names. First it takes those out of the text, and the numbers.
    let program = call(read, marks.take_out(V0, V1), lit(&format!("{FIRST_BIT}{}", stack(&["Cmd"])), E));
    let parse_with = d.define(E, E, append(V1, lit(END, program)));
    let parse = d.unary(|x| call(parse_with, lit("1", x.clone()), given(x)));
    vec![("NAMES_GIVEN", given_from), ("NAMED_TOKENS", tokens), ("NAMED_TOKENIZE", tokenize), ("NAMED_READ", read), ("NAMED_PARSE", parse)]
}
