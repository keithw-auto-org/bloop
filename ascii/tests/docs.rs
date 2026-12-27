//! The documents in `lib` agree with the code about symbols and functions.

use bloop::{Checker, Tail, Term};
use bloop_ascii::functions::*;
use bloop_ascii::printer_definitions;
use bloop_ascii::symbols::{SYMBOL_BITS, SYMBOLS, Sym};

const PRINTER_MD: &str = include_str!("../lib/printer.md");

/// The first two cells of each row in the table after a heading.
fn table(heading: &str) -> Vec<[&'static str; 2]> {
    let (_, section) = PRINTER_MD.split_once(heading).expect(heading);
    let rows = section.lines().skip_while(|line| !line.starts_with("| ---")).skip(1);
    rows.take_while(|line| line.starts_with('|'))
        .map(|line| {
            let mut cells = line.split('|').skip(1).map(str::trim);
            [cells.next().unwrap(), cells.next().unwrap()]
        })
        .collect()
}

#[test]
fn symbols() {
    assert!(PRINTER_MD.contains(&format!("{SYMBOL_BITS}-bit symbols")));
    let mut symbols = SYMBOLS.iter();
    for [codes, names] in table("## The symbols") {
        // Each row has the next few symbols, and lists their codes, or gives
        // the first and last of three or more.
        let row: Vec<_> = names.split(", ").map(|_| symbols.next().expect(names)).collect();
        let actual: Vec<_> = row.iter().map(|sym| format!("{sym:?}").to_uppercase()).collect();
        assert_eq!(names, actual.join(", "));
        let code: Vec<_> = row.iter().map(|sym| format!("`{}`", sym.code())).collect();
        let actual = match &code[..] {
            [first, _, .., last] => format!("{first}–{last}"),
            _ => code.join(", "),
        };
        assert_eq!(codes, actual, "the codes of {names}");
    }
    assert_eq!(symbols.next(), None, "a symbol is missing");
}

/// What the function `f` gives for the input bit b, with `sym` on the stack
/// and v0 below it.
fn look_up(f: u32, b: bool, sym: Sym) -> Term {
    let mut checker = Checker::default();
    printer_definitions().iter().for_each(|cmd| checker.run(cmd).unwrap());
    let stack = Term::var(0).after(sym.code().bytes().map(|b| b == b'1'));
    let call = Term::call(f, stack.after([b]), Term::e());
    checker.normalize(&call, None).unwrap().unwrap()
}

/// A rule as the table shows it: the text in backticks, then the symbols that
/// replace the one on top of the stack.
fn rule(sym: Sym, b: bool) -> String {
    let text = look_up(SAY, b, sym);
    assert_eq!(text.tail, Tail::E);
    let byte = |bits: &[bool]| bits.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b));
    let text = String::from_utf8(text.bits.chunks(8).map(byte).collect()).unwrap();
    let mut parts = match &text[..] {
        "" => vec![],
        "\n" => vec!["line feed".to_string()],
        text => vec![format!("`{text}`")],
    };
    let stack = look_up(NEXT, b, sym);
    let mut bits = &stack.bits[..];
    while !bits.is_empty() {
        let (code, rest) = bits.split_at(SYMBOL_BITS);
        let code = code.iter().fold(0, |n, &b| 2 * n + usize::from(b));
        parts.push(format!("{:?}", SYMBOLS[code]).to_uppercase());
        // An index starts with no bits, as the code 0.
        bits = if SYMBOLS[code] == Sym::IdxM { &rest[1..] } else { rest };
    }
    // An error drops the rest of the stack.
    assert_eq!(stack.tail, if parts == ["ERR"] { Tail::E } else { Tail::Var(0) });
    if parts.is_empty() { "nothing".into() } else { parts.join(" ") }
}

#[test]
fn rules() {
    // The table says what these do in words.
    let special = [Sym::IdxM, Sym::IdxD, Sym::Err];
    let mut expected = String::new();
    for sym in SYMBOLS.iter().filter(|sym| !special.contains(sym)) {
        let name = format!("{sym:?}").to_uppercase();
        expected += &format!("| {name} | {} | {} |\n", rule(*sym, false), rule(*sym, true));
    }
    assert!(PRINTER_MD.contains(&expected), "the table of rules should be:\n{expected}");
}

#[test]
fn functions() {
    let mut expected = Vec::new();
    for (i, &(name, f)) in PRINTER_FUNCTIONS.iter().enumerate() {
        if f == SAY || f == NEXT {
            // A table's functions come after what is before it, its root last.
            let first = PRINTER_FUNCTIONS[i - 1].1 + 1;
            expected.push([format!("`f{first}`–`f{f}`"), format!("`{name}`, the last")]);
        } else {
            expected.push([format!("`f{f}`"), format!("`{name}`")]);
        }
    }
    // A named function's first cell also shows its arguments.
    let actual = table("## The functions").into_iter().map(|[call, name]| {
        let f = call.split_once(' ').map_or(call.into(), |(f, _)| format!("{f}`"));
        [f, name.to_string()]
    });
    assert_eq!(actual.collect::<Vec<_>>(), expected);
}

#[test]
fn other_function_numbers() {
    // Apart from that table, the only numbers are the printer's main function,
    // and where the numbering of its two parts starts.
    let allowed = [PRINT, 0, DECIMAL, DECIMAL + 1];
    let outside = PRINTER_MD.lines().filter(|line| !line.starts_with("| `f"));
    for word in outside.flat_map(|line| line.split(|c: char| !c.is_ascii_alphanumeric())) {
        if let Some(Ok(f)) = word.strip_prefix('f').map(str::parse) {
            assert!(allowed.contains(&f), "{word} may go stale here; use its name");
        }
    }
}

#[test]
fn parser_functions() {
    let text = include_str!("../lib/parser.md");
    let functions = [
        ("NUL_FREE", NUL_FREE), ("CODE", CODE), ("TWICE", TWICE), ("PLUS", PLUS), ("TEN", TEN),
        ("VALUE", VALUE), ("READ_FROM", READ_FROM), ("READ", READ), ("PARSE", PARSE),
    ];
    let mut rows = text.lines().filter(|line| line.starts_with("| `f"));
    for (name, f) in functions {
        let row = rows.next().unwrap();
        assert!(row.starts_with(&format!("| `f{f} ")), "{name} is f{f}: {row}");
        assert_eq!(row.split('|').nth(2).unwrap().trim(), format!("`{name}`"));
    }
    assert!(rows.next().is_none());
}

#[test]
fn meaning_function() {
    let text = include_str!("../lib/meaning.md");
    assert!(text.contains(&format!("`f{MEANING} x e` is")));
}
