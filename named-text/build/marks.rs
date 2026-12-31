//! The second pass of `print`: puts names and numbers in where the first one left marks. And the
//! first one of `parse`, which does the opposite.

use crate::decimal::*;
use crate::define::*;
use crate::helpers::*;
use crate::list::Lists;
use crate::names::{Names, seven};
use crate::symbols::marks::*;
use bloop::Term;

pub struct Marks {
    put_in: u32,
    missing: u32,
    take_out: u32,
}

/// Where the functions are that put things in: outside of numbers, and in one, by what it's for.
const TEXT: &str = "000";
const IN_CALL: &str = "001";
const IN_EQUATION: &str = "010";
const IN_THEOREM: &str = "011";
const IN_NUMBER: &str = "100";

impl Marks {
    /// A text with the names and numbers for its marks. `names` has all
    /// names. Those of functions and of theorems follow from that, and are only worked out once,
    /// since the evaluator remembers them.
    pub fn put_in(&self, text: Term, names: Term) -> Term {
        call(self.put_in, text, lit(&format!("{FIRST_BIT}{TEXT}00"), names))
    }

    /// Something for each number of a function or theorem that there is no name for, and for each
    /// number that has zeros at its end.
    pub fn missing(&self, text: Term, names: Term) -> Term {
        call(self.missing, text, lit(&format!("{FIRST_BIT}{TEXT}00"), names))
    }

    /// A text with marks for its names and numbers. `names` has all names.
    pub fn take_out(&self, text: Term, names: Term) -> Term {
        call(self.take_out, text, lit(&format!("{FIRST_BIT}{AT_WORD}0"), names))
    }
}

/// Where the function is that takes them out: at the start of a word, in a keyword that a name
/// comes after, and in that name. In bits. In any other word.
/// Before the dot in the name of a function or theorem, and after that. In a number.
const AT_WORD: &str = "0000";
const KEYWORD: &str = "0001";
const NAME: &str = "0010";
const BITS: &str = "0011";
const OTHER: &str = "0101";
const FUNCTION_DOT: &str = "0110";
const THEOREM_DOT: &str = "0111";
const FUNCTION: &str = "1000";
const THEOREM_NAME: &str = "1001";
const DIGITS: &str = "1010";

pub fn generate(
    d: &mut Defs, h: &Helpers, names: &Names, lists: &Lists,
) -> (Marks, Vec<(&'static str, u32)>) {
    // After the state come the number so far, with the last bit first, how many names were
    // given, and all names.
    let numeral = || call(REVAPP, part(V0), E);
    let (given, all) = (|| part(after(V0)), || after(after(V0)));
    let name = |state: &str| {
        lists.item(numeral(), names.of_kind(state != IN_THEOREM, all()))
    };
    let next_given = || lists.item(given(), all());
    let next = |state: &str, c: Option<u8>| -> Term {
        let to = |state: &str, data: Term| lit(state, data);
        match (state, c) {
            (TEXT, Some(CALL)) => to(IN_CALL, V0),
            (TEXT, Some(EQUATION)) => to(IN_EQUATION, V0),
            (TEXT, Some(THEOREM)) => to(IN_THEOREM, V0),
            (TEXT, Some(NUMBER)) => to(IN_NUMBER, V0),
            (TEXT, Some(GIVEN)) => to(TEXT, lit("0", pair(one(SUCC, given()), all()))),
            (TEXT, _) => to(TEXT, V0),
            (_, Some(BIT_0)) => to(state, lit("10", V0)),
            (_, Some(BIT_1)) => to(state, lit("11", V0)),
            _ => to(TEXT, lit("0", after(V0))),
        }
    };
    let put_in = h.by_characters(d, 3, |state, c| {
        let out = match (state, c) {
            (TEXT, Some(CALL | EQUATION | THEOREM | NUMBER)) => E,
            (TEXT, Some(GIVEN)) => names.spell(next_given()),
            (TEXT, _) => V1,
            (IN_NUMBER, Some(END)) => one(DECIMAL, numeral()),
            (_, Some(END)) => names.spell(name(state)),
            _ => E,
        };
        (out, next(state, c))
    }, |_| E);
    let missing = h.by_characters(d, 3, |state, c| {
        let out = match (state, c) {
            (TEXT, _) => E,
            (IN_NUMBER, Some(END)) => not(one(lists.plain, numeral())),
            (_, Some(END)) => not(and(one(lists.plain, numeral()), name(state))),
            _ => E,
        };
        // This doesn't need how many names were given. If it counted them, its state would be
        // another one after each, and what it does with a text couldn't be used again.
        let next = match (state, c) {
            (TEXT, Some(GIVEN)) => lit(TEXT, V0),
            _ => next(state, c),
        };
        (out, next)
    }, |_| E);

    // And taking them out. What comes after the state is the name or number so far, in the same
    // way, and then all names.
    let keep = |state: &str, bits: Term| (E, lit(state, append(one(CODE, call(REVAPP, bits, E)), V0)));
    let number = |mark: u8, n: Term, rest: Term| {
        // A mark for each bit, and one for the end.
        lit(&bytes(&[mark]), append(n, lit(&bytes(&[END]), rest)))
    };
    let as_marks = d.define_rec(|n| {
        [E, lit(&bytes(&[BIT_0]), one(n, V0)), lit(&bytes(&[BIT_1]), one(n, V0))]
    });
    // The number with these digits, the lowest one first. Raw text's function for this only keeps
    // 32 bits, but here that doesn't matter: this is only a guess.
    let value = d.define_rec(|n| [E, one(TEN, one(n, V0)), one(SUCC, one(n, V0))]);
    let take_out = h.by_characters(d, 4, |state, c| {
        let done = |state: &str| lit(state, lit("0", after(V0)));
        let found = |kind: char, mark: u8, then: Term| {
            let name = lit(&seven(kind), call(REVAPP, part(V0), E));
            let n = one(TAIL, lists.look_up(name, names.of_kind(kind == 'f', after(V0))));
            number(mark, one(as_marks, n), then)
        };
        let copy = |state: &str| (V1, lit(state, V0));
        match (state, c) {
            // Marks can't be in a text.
            (_, Some(CALL..=END)) => (lit(&bytes(b"\0"), E), lit(OTHER, V0)),
            (AT_WORD, Some(b'd' | b'r' | b'i')) => copy(KEYWORD),
            (AT_WORD, Some(b'0' | b'1')) => copy(BITS),
            (AT_WORD, Some(b'f')) => (E, lit(FUNCTION_DOT, V0)),
            (AT_WORD, Some(b't')) => (E, lit(THEOREM_DOT, V0)),
            (AT_WORD, Some(b'v')) => (V1, lit(DIGITS, V0)),
            (KEYWORD, Some(b' ')) => copy(NAME),
            (KEYWORD, _) => copy(KEYWORD),
            (NAME, Some(b' ')) => (lit(&bytes(&[GIVEN]), V1), lit(AT_WORD, V0)),
            (NAME, _) => (E, lit(NAME, V0)),
            // What comes after the dot is like a word.
            (AT_WORD | BITS | OTHER, Some(b' ')) | (BITS, Some(b'.')) => copy(AT_WORD),
            (BITS, Some(b'0' | b'1')) => copy(BITS),
            (AT_WORD | BITS | OTHER, _) => copy(OTHER),
            (FUNCTION_DOT, _) => (E, lit(FUNCTION, V0)),
            (THEOREM_DOT, _) => (E, lit(THEOREM_NAME, V0)),
            (FUNCTION, Some(b' ')) => (found('f', CALL, V1), done(AT_WORD)),
            (FUNCTION, Some(b'@')) => (found('f', EQUATION, V1), done(OTHER)),
            (THEOREM_NAME, Some(b' ')) => (found('t', THEOREM, V1), done(AT_WORD)),
            // 7 bits are enough for a character.
            (FUNCTION | THEOREM_NAME, _) => keep(state, call(h.take, V1, lit(&"1".repeat(7), E))),
            (DIGITS, Some(c @ b'0'..=b'9')) => {
                keep(DIGITS, lit(&format!("0{}", "1".repeat((c - b'0').into())), E))
            }
            (DIGITS, Some(b' ')) => {
                (number(NUMBER, one(as_marks, one(value, part(V0))), V1), done(AT_WORD))
            }
            _ => (lit(&bytes(b"\0"), E), lit(OTHER, V0)),
        }
    }, |_| E);
    let marks = Marks { put_in, missing, take_out };
    let functions = vec![
        ("MARKS_PUT_IN", put_in), ("MARKS_MISSING", missing), ("MARKS_TAKE_OUT", take_out),
        ("MARKS_VALUE", value), ("MARKS_OF_NUMBER", as_marks),
    ];
    (marks, functions)
}
