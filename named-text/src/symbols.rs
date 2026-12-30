//! What can be on the stacks of the printer and the parser. The build script includes this to
//! generate them.

/// How many bits something on a stack takes. After it comes some data: a 1 for each call that
/// ends with a term, and then a 0.
pub const WIDTH: usize = 7;

/// What comes next in a program.
pub const PRINTER: &[&str] = &[
    // Between commands, and one that starts with a 0 or a 1.
    "Cmd", "Cmd0", "Cmd1",
    // A term, and one that starts with a 0 or a 1. And the rest of one after some bits.
    "Term", "Term0", "Term1", "Bit", "Rest", "Rest0", "Rest1",
    // Whether a call has parentheses, at the start of a term or after some bits.
    "Paren", "RestParen",
    // An index, whose bits so far are below, the last one first, and one that has another bit.
    // It's that of a variable, a function that is called, one that an induction is about, one
    // whose equation is meant, or a theorem.
    "VarM", "VarD", "CallM", "CallD", "ArgM", "ArgD", "EqnM", "EqnD", "ThmM", "ThmD",
    "Fact", "Eqn", "Case", "Case1", "PathS", "PathS0", "PathS1", "Path", "Path0", "Path1", "How",
];

/// What the parser expects next.
pub const PARSER: &[&str] = &[
    // Between commands, the rest of a keyword, and a word that gives a name.
    "Cmd", "Keyword", "Given",
    // A term, the rest of one after some bits, and after the dot that follows those.
    "Term", "Rest", "Dot", "Space", "Open", "Close",
    // The digits of a variable. This and those below have what was read of the word after them.
    "Digits",
    // The name of a function up to a space, or up to an `@`, or either of those. And of a
    // theorem. Before these, the dot after `f` or `t` comes.
    "Function", "Equation", "Either", "Theorem", "DotF", "DotE", "DotEither", "DotT",
    "Argument", "Fact", "Eqn", "Case", "Path", "How",
];

/// The code of something on a stack. Only `Cmd` starts with a 1, since it's always the last one,
/// and what is below it are the names. All zeros is for a mistake.
pub fn code(list: &[&str], name: &str) -> String {
    let n = list.iter().position(|&n| n == name).unwrap_or_else(|| panic!("there is no {name}"));
    let last = 1 << (WIDTH - 1);
    assert!(n < last);
    format!("{:0WIDTH$b}", if name == "Cmd" { last } else { n })
}

pub const MISTAKE: &str = "0000000";

/// The name for a code.
pub fn symbol<'a>(list: &[&'a str], bits: &str) -> Option<&'a str> {
    list.iter().find(|name| code(list, name) == bits).copied()
}
