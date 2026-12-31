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
    "Term", "Term0", "Term1", "Bit", "Rest", "Rest0", "Rest1", "RestBit",
    // Whether a call has parentheses, at the start of a term or after some bits.
    "Paren", "RestParen",
    // An index, and one that has another bit. It's that of a variable, a function that is
    // called, or called right after some bits, one whose equation is meant, or a theorem.
    "VarM", "VarD", "CallM", "CallD", "RestCallM", "RestCallD", "EqnM", "EqnD", "ThmM", "ThmD",
    "Fact", "Eqn", "Case", "Case1", "PathS", "PathS0", "PathS1", "Path", "Path0", "Path1", "How",
];

/// What the parser expects next.
pub const PARSER: &[&str] = &[
    // Between commands, the rest of a keyword, and a name that is given.
    "Cmd", "Keyword", "Given",
    // A term, the rest of one after some bits, and after the dot that follows those.
    "Term", "Rest", "Dot", "Space", "Open", "Close",
    // The mark for a call, and the bits of any number.
    "Call", "Bits",
    "Fact", "Eqn", "Case", "Path", "How",
];

/// The code of something on a stack. Only `Cmd` starts with a 1, since it's always the last one,
/// and what is below it are the names. All zeros is for a mistake.
pub fn code(list: &[&str], name: &str) -> String {
    let n = list.iter().position(|&n| n == name).unwrap_or_else(|| panic!("there is no {name}"));
    let last = 1 << (WIDTH - 1);
    assert!(n < last);
    format!("{:0WIDTH$b}", if name == "Cmd" { last } else { n })
}

/// Marks in a text that take the place of a name or number. Each of the first four is followed
/// by a number: a mark for each bit, and one for the end.
pub mod marks {
    pub const CALL: u8 = 0x81;
    pub const EQUATION: u8 = 0x82;
    pub const THEOREM: u8 = 0x83;
    pub const NUMBER: u8 = 0x84;
    /// The next name that is given.
    pub const GIVEN: u8 = 0x85;
    pub const BIT_0: u8 = 0x86;
    pub const BIT_1: u8 = 0x87;
    pub const END: u8 = 0x88;
}

pub const MISTAKE: &str = "0000000";

/// The name for a code.
pub fn symbol<'a>(list: &[&'a str], bits: &str) -> Option<&'a str> {
    list.iter().find(|name| code(list, name) == bits).copied()
}
