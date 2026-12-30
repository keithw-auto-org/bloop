//! What can be on the stacks of the printer and the parser, and the states of the other
//! functions. The build script includes this to generate them.

/// How many bits something on a stack takes.
pub const WIDTH: usize = 7;

/// What the printer expects next. Those that end in `_` expect the bit of an item that
/// is a bit, after the 0 that says so.
pub const PRINTER: &[&str] = &[
    // Between commands, and one that starts with a 0 or a 1.
    "Cmd", "Cmd_", "Cmd0", "Cmd0_", "Cmd1", "Cmd1_",
    // A name that is given or used, for a function or theorem, after some bits of its start.
    "GivenF", "GivenF1", "GivenF10", "GivenF101", "GivenF1010", "GivenF10101",
    "GivenT", "GivenT1", "GivenT10", "GivenT101", "GivenT1010", "GivenT10101",
    "UsedF", "UsedF1", "UsedF10", "UsedF101", "UsedF1010", "UsedF10100",
    "UsedT", "UsedT1", "UsedT10", "UsedT101", "UsedT1010", "UsedT10100",
    // The same for a function whose equation is meant.
    "UsedE", "UsedE1", "UsedE10", "UsedE101", "UsedE1010", "UsedE10100",
    // The rest of a name, and that of one like that. And how many bits of a character are left.
    "Name", "Name1", "Name10", "Name101", "NameE", "NameE1", "NameE10", "NameE101",
    "Char8", "Char7", "Char6", "Char5", "Char4", "Char3", "Char2", "Char1",
    // A term, one that can't have parentheses, and the rest of one after some bits.
    "Term", "Term_", "Bare", "Bare_", "Term0", "Term0_", "Term1", "Term1_", "Bit", "Bit_",
    "Rest", "Rest_", "Rest0", "Rest0_", "Rest1", "Rest1_",
    // Parentheses.
    "Open1", "Open11", "RestOpen1", "RestOpen11", "Close", "Close1", "Close11",
    // The index of a variable, whose bits so far are below, and one that has another bit.
    "VarM", "VarM_", "VarD", "VarD_",
    "Fact", "Fact_", "Eqn", "Eqn_", "Case", "Case_", "Case1", "Case1_",
    "PathS", "PathS_", "PathS0", "PathS0_", "PathS1", "PathS1_",
    "Path", "Path_", "Path0", "Path0_", "Path1", "Path1_", "How", "How_",
];

/// What the parser expects next.
pub const PARSER: &[&str] = &[
    // Between commands, the rest of a keyword, and a name that is given, before its `f.` or
    // `t.`.
    "Cmd", "Keyword", "GivenF", "GivenT",
    // The rest of a name, up to a space or an `@`.
    "Name", "NameAt",
    // A term, the rest of one after some bits, and after the dot that follows those.
    "Term", "Rest", "Dot", "Space", "Close",
    // The digits of a variable, and the name of a function that is called, or whose equation
    // is meant. For these, what was read is below. The last is before the dot of its `f.`.
    "Digits", "Either", "Either0",
    "Function", "Fact", "Eqn", "Case", "Path", "How",
];

/// The code of something on a stack. All zeros is for a mistake.
pub fn code(list: &[&str], name: &str) -> String {
    let n = list.iter().position(|&n| n == name).unwrap_or_else(|| panic!("there is no {name}"));
    format!("{:0WIDTH$b}", n + 1)
}

pub const MISTAKE: &str = "0000000";

/// The name for a code.
pub fn symbol<'a>(list: &[&'a str], bits: &str) -> Option<&'a str> {
    list.iter().find(|name| code(list, name) == bits).copied()
}
