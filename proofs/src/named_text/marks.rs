//! What some functions do with the text that `print` writes, once its names and numbers are in:
//!
//! - the first pass of `parse` takes them out again, so that the text has marks,
//! - the function that collects the names that are given gives those, in order,
//! - and `tokenize` leaves the text as it is.
//!
//! All of these go over characters, and the proof is the same for them.

use crate::raw_text::numerals::Numerals;
use crate::strings::{Strings, and, app, inside_if, not, tagged, yes};
use bloop::{Command, Tail, Term};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{MISTAKE, PRINTER, WIDTH, code, marks};
use bloop_prove::*;
use bloop_raw_text::functions::{
    BYTE, CODE, DECIMAL, DIGITS, EQUAL, REVAPP, STARTS1, SUCC, TAIL, TEXT, UNPAIR,
};

/// What a function that goes over characters has at the start of one: a 1 for each bit that
/// comes before the last one, and a 0. After that come the bits that were read, the last one
/// first. So it's always 8 bits.
const FIRST_BIT: &str = "11111110";

/// What `put_in` has outside of numbers.
const OUTSIDE: &str = "000";

#[derive(Clone, Copy, PartialEq)]
pub enum Gives {
    /// The text with marks for its names and numbers.
    Marks,
    /// The names that are given.
    Names,
    /// The text itself.
    Text,
}

/// What a function does with the characters of a name.
#[derive(Clone, Copy, PartialEq)]
enum With {
    Collects,
    Skips,
    /// Puts them out as an item of a list.
    Lists,
    Copies,
}

/// A function that goes over text, and its states: at the start of a word, right after the dot
/// that follows some bits, in bits, in another word, and in a number. Then those in which it
/// goes over the characters of a name after its dot: for functions, theorems, and one that is
/// given. And the one before a name that is given.
struct Reader {
    gives: Gives,
    f: u32,
    at_word: &'static str,
    after_dot: &'static str,
    bits: &'static str,
    other: &'static str,
    number: &'static str,
    names: [(&'static str, With); 3],
    before_given: &'static str,
}

impl Reader {
    fn new(gives: Gives) -> Reader {
        match gives {
            // Its states have a name or number after them, which is empty at first. The states
            // for names here are without that.
            Gives::Marks => Reader {
                gives, f: MARKS_TAKE_OUT, at_word: "00000", after_dot: "00000", bits: "00110",
                other: "01010", number: "10100",
                names: [("1000", With::Collects), ("1001", With::Collects), ("0010", With::Skips)],
                before_given: "00100",
            },
            Gives::Names => Reader {
                gives, f: NAMES_GIVEN, at_word: "000", after_dot: "000", bits: "110", other: "001",
                number: "001", names: [("001", With::Skips), ("001", With::Skips), ("101", With::Lists)],
                before_given: "011",
            },
            Gives::Text => Reader {
                gives, f: NAMED_TOKENS, at_word: "00", after_dot: "01", bits: "01", other: "01",
                number: "01", names: [("01", With::Copies); 3], before_given: "00",
            },
        }
    }

    /// What it gives for a text, from the start of a character on.
    fn read(&self, text: &Term, state: &str, data: &Term) -> Term {
        call(self.f, text, &lit(&format!("{FIRST_BIT}{state}"), data))
    }

    /// What comes after its state: the tables for functions and theorems, or nothing.
    fn data(&self, tables: &Term) -> Term {
        if self.gives == Gives::Marks { tables.clone() } else { E }
    }
}

/// Text that `print` wrote for a whole program, as one of those functions sees it.
///
/// `commands` is the function for the commands that give a name.
pub fn theorem(p: &mut Prover, s: Strings, gives: Gives, commands: u32, lists: &[Thm]) -> Thm {
    let reader = Reader::new(gives);
    p.with_local_rules(|p| {
        characters(p, s, &reader);
        // What this uses about numbers takes them apart, so it's only for this.
        let numbers = p.with_local_rules(|p| numbers(p, s, &reader));
        let names = whole_names(p, s, &reader);
        let mut facts = with_lists(p, s, &reader, &names, lists);
        facts.push(under_more(p, &numbers, 2));
        facts.into_iter().for_each(|t| p.rule(t));
        whole_text(p, s, &reader, commands, About::Reader)
    })
}

/// What `whole_text` proves.
#[derive(Clone, Copy)]
enum About<'a> {
    /// What a reader gives.
    Reader,
    /// That only the marks matter for `missing`. This has a function for the plain stack.
    OnlyMarks(&'a dyn Fn(&Term) -> Term),
    /// That no name is missing in other lists either.
    Lists(&'a OtherLists<'a>),
}

/// Two kinds of lists that are made from the same names, and what is known about them: if a
/// name number v0 is in one for v1, it's in the other one. v2 has more conditions.
pub struct OtherLists<'a> {
    pub from: &'a dyn Fn(&Term) -> Term,
    pub to: &'a dyn Fn(&Term) -> Term,
    pub known: &'a [Thm],
}

/// If no name is missing in some lists, for a program v0, none is in some others. Both are made
/// from the names v1.
pub fn none_missing(p: &mut Prover, s: Strings, lists: &OtherLists) -> Thm {
    p.with_local_rules(|p| whole_text(p, s, &Reader::new(Gives::Text), 0, About::Lists(lists)))
}

/// Whether a name is missing only depends on the marks: what `print` writes with those, for a
/// program v0 and lists v1, is the same for this as the marks alone.
pub fn only_marks_matter(p: &mut Prover, s: Strings) -> Thm {
    p.with_local_rules(|p| {
        let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
        p.both_rule(f, &V1, &after(&s.pair(&V0, &V1)), &V1, &[]);
        let plain = super::parsing::plain_stack(p);
        whole_text(p, s, &Reader::new(Gives::Text), 0, About::OnlyMarks(&plain))
    })
}

pub fn prove() -> Vec<Command> {
    let definitions = bloop_named_text::definitions();
    let mut p = Prover::new(definitions.clone());
    let s = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    let lists = p.with_local_rules(|p| super::list::theorems(p, s));
    let commands = commands(&mut p);
    for gives in [Gives::Marks, Gives::Names, Gives::Text] {
        let t = theorem(&mut p, s, gives, commands, &lists);
        p.qed(&t);
    }
    p.finish(definitions.len()).program
}

/// Adds a function that gives a bit for each command of a program that gives a name. It goes
/// through that like the printer.
pub fn commands(p: &mut Prover) -> u32 {
    p.define(|f| {
        let step = |b: &str| {
            let key = lit(b, &V1);
            app(&one(COPY_COMMANDS_SAY, &key), &call(f, &V0, &one(RUN_NEXT, &key)))
        };
        [E, step("0"), step("1")]
    })
}

fn part(x: &Term) -> Term {
    one(UNPAIR, x)
}

fn after(x: &Term) -> Term {
    one(AFTER_CODE, x)
}

/// A name as an item of a list.
fn as_item(name: &Term) -> Term {
    app(&one(NAMES_GROUPED, name), &lit("00000000", &E))
}

fn characters(p: &mut Prover, s: Strings, reader: &Reader) {
    // What comes after an index code.
    let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &after(&s.pair(&V0, &V1)), &V1, &[]);
    // Reversing something twice changes nothing.
    let rev = |x: &Term| one(s.rev, x);
    for b in ["0", "1"] {
        let f = p.define(|f| {
            let more = |c: &str| app(&call(f, &V0, &V1), &lit(c, &E));
            [lit(b, &E), more("0"), more("1")]
        });
        p.both_rule(f, &V1, &rev(&app(&V0, &lit(b, &E))), &lit(b, &rev(&V0)), &[]);
    }
    let f = p.define(|f| [E, lit("0", &call(f, &V0, &V1)), lit("1", &call(f, &V0, &V1))]);
    p.both_rule(f, &V1, &rev(&rev(&V0)), &V0, &[]);

    // For a name whose characters have 7 bits: the 8th one is always 0, and `spell` writes it.
    // v1 says how many of them are left in a character, from 7 to 1. Then it has the ones that
    // were read, the last one first, the text after the name, and the data of the function.
    let (read, rest) = (part(&V0), after(&V0));
    let table = |p: &mut Prover, row: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (1..8).map(|left| (format!("{left:03b}"), row(left))).collect();
        let f = p.table(&rows, &subst(&row(7), &[(0, E)]));
        one(f, &V1)
    };
    let here = table(p, &|left| match left {
        7 => lit(FIRST_BIT, &E),
        _ => lit(&format!("{}0", "1".repeat(left)), &read),
    });
    let spelled = table(p, &|left| lit(&"1".repeat(8 - left), &E));
    let grouped = table(p, &|left| if left == 7 { E } else { lit(&"1".repeat(left), &E) });
    let so_far = table(p, &|left| if left == 7 { E } else { read.clone() });
    let one_more = table(p, &|left| if left == 7 { E } else { yes() });
    let (text, data) = (table(p, &|_| part(&rest)), reader.data(&table(p, &|_| after(&rest))));
    let at_start = table(p, &|left| if left == 7 { yes() } else { E });
    let with = |b: &str, left: usize| if left == 7 { lit(b, &E) } else { lit(b, &read) };
    let fine = ["0", "1"].map(|b| table(p, &|left| {
        if left > 1 { yes() } else { one(NAMES_IS_CHARACTER, &with(b, left)) }
    }));
    let allowed = call(NAMES_CHARACTERS, &V0, &here);
    let spell = call(NAMES_SPELL, &V0, &spelled);
    let go = |text: &Term, at: &Term, state: &str, data: &Term| {
        call(reader.f, text, &app(at, &lit(state, data)))
    };
    let start = lit(FIRST_BIT, &E);

    let mut done = Vec::new();
    for (state, does) in reader.names {
        if done.contains(&state) {
            continue;
        }
        done.push(state);
        // Its data, with these characters added, the last bit first.
        let added = |read: &Term, data: &Term| {
            if does == With::Collects { app(&one(CODE, read), data) } else { data.clone() }
        };
        // What it puts out for a character with these bits, the last one first.
        let gives = |read: &Term| match does {
            With::Collects | With::Skips => E,
            With::Lists => lit("1", &rev(read)),
            With::Copies => app(&rev(read), &lit("0", &E)),
        };
        // The last bit of a character, where only it matters what the others were. v0 has those,
        // v1 is the text after them, v2 the data, and v3 another condition.
        for b in ["0", "1"] {
            let all = lit(b, &V0);
            let when = |t: &Term| and(&one(NAMES_IS_CHARACTER, &all), &and(&V3, &tagged(t)));
            let now = go(&lit(&format!("{b}0"), &V1), &lit("10", &V0), state, &reader.data(&V2));
            let then = go(&V1, &start, state, &added(&all, &reader.data(&V2)));
            let then = app(&gives(&all), &then);
            let t = p.prove(&when(&now), &when(&then), &[(0, 7)]);
            let t = p.simplify(&t);
            p.rule(t);
        }
        let next = ["0", "1"].map(|b| table(p, &|left| {
            let read = with(b, left);
            let (text, data) = (part(&rest), after(&rest));
            let (left, read, data) = match left {
                1 => (7, E, added(&read, &data)),
                _ => (left - 1, read, data),
            };
            lit(&format!("{left:03b}"), &s.pair(&read, &s.pair(&text, &data)))
        }));
        let out = ["0", "1"].map(|b| table(p, &|left| {
            if left > 1 { E } else { gives(&with(b, left)) }
        }));
        let f = p.define(|f| {
            let step = |b: usize| and(&fine[b], &call(s.then, &call(f, &V0, &next[b]), &out[b]));
            [and(&at_start, &tagged(&go(&text, &start, state, &data))), step(0), step(1)]
        });
        let l = and(&allowed, &tagged(&go(&app(&spell, &text), &here, state, &data)));
        let all = call(REVAPP, &V0, &so_far);
        // What was read of a character hasn't come out yet.
        let whole = match does {
            With::Collects | With::Skips => E,
            With::Lists => app(&one_more, &app(&rev(&so_far), &call(NAMES_GROUPED, &V0, &grouped))),
            With::Copies => app(&rev(&so_far), &spell),
        };
        let then = app(&whole, &go(&text, &start, state, &added(&all, &data)));
        let t = p.both(f, &V1, &l, &and(&allowed, &tagged(&then)), &[(1, 3)]);
        // From the start of a character.
        let t = p.inst(&t, &[(1, lit("1110", &s.pair(&V2, &V3)))]);
        let t = p.simplify(&t);
        // The first character, and the dot, may have come out before.
        for kind in [b'f', b't'] {
            let before = match does {
                With::Lists => format!("1{}", &bytes(&[kind])[..7]),
                With::Copies => bytes(&[kind, b'.']),
                _ => continue,
            };
            let t = p.within(&call(s.then, &HOLE, &lit(&before, &E)), &t);
            let t = p.simplify(&t);
            p.rule(t);
        }
        p.rule(t);
    }
}

/// Taking a number out of a text: v0, with a space and v1 after it.
pub fn number_taken_out(p: &mut Prover, s: Strings) -> Thm {
    let t = p.with_local_rules(|p| numbers(p, s, &Reader::new(Gives::Marks)));
    p.inst(&t, &[(2, E)])
}

/// A number without zeros at its end comes through as well: v0, with v1 after it, and v2 as the
/// data. This is with a space, which always follows.
fn numbers(p: &mut Prover, s: Strings, reader: &Reader) -> Thm {
    let n = Numerals::new(p, s);
    let space = |t: &Term| lit(&bytes(b" "), t);
    let text = |number: &Term| app(&one(DECIMAL, number), &space(&V1));
    let after_it = reader.read(&V1, reader.at_word, &V2);
    if reader.gives == Gives::Marks {
        // Its state is the digits so far.
        let state = &reader.number[..reader.number.len() - 1];
        n.read_digits(p, |text, data| reader.read(text, state, data));
        // The value of the digits is that of all of them.
        let t = p.induct(n.value, &V1, &one(MARKS_VALUE, &V0), &[]);
        let t = p.inst(&t, &[(1, E)]);
        p.rule_back(&t);
        let known = [E, app(&V0, &yes())].map(|number| {
            p.simp(&reader.read(&text(&number), reader.number, &V2))
        });
        return any_number(p, s, &known);
    }
    // The digits are characters that it copies or skips, at most nine ones each.
    let copies = reader.gives == Gives::Text;
    let out = |x: &Term, t: &Term| if copies { app(x, t) } else { t.clone() };
    let read = |text: &Term| reader.read(text, reader.number, &E);
    let digit = |x: &Term| one(n.digit, x);
    let (l, r) = (read(&app(&one(BYTE, &V0), &V1)), out(&one(BYTE, &V0), &read(&V1)));
    let when = |t: &Term| and(&digit(&V0), &and(&V3, &tagged(t)));
    for before in [E, V4] {
        // The same after other digits.
        let t = p.prove(&when(&app(&before, &l)), &when(&app(&before, &r)), &[(0, 11)]);
        let t = p.simplify(&t);
        p.rule(t);
    }
    // v1 has the ones of a digit so far, and then the text after all of them.
    let (ones, rest) = (part(&V1), after(&V1));
    let f = p.define(|f| {
        // The lowest digit is the last one in the text.
        let end = call(f, &V0, &s.pair(&E, &app(&one(BYTE, &ones), &rest)));
        let read = reader.read(&rest, reader.number, &E);
        [
            and(&not(&ones), &tagged(&read)),
            and(&digit(&ones), &end),
            call(f, &V0, &s.pair(&lit("1", &ones), &rest)),
        ]
    });
    let valid = call(n.valid, &V0, &ones);
    let digits = call(TEXT, &V0, &ones);
    let l = and(&valid, &tagged(&read(&app(&digits, &rest))));
    let r = and(&valid, &tagged(&out(&digits, &read(&rest))));
    let t = p.both(f, &V1, &l, &r, &[]);
    let t = p.inst(&t, &[(0, one(DIGITS, &V0)), (1, lit("0", &V1))]);
    let t = p.simplify(&t);
    let t = p.within(&one(TAIL, &HOLE), &t);
    let t = p.simplify(&t);
    p.rule(t);
    // The text of a number is that of its digits, or otherwise a 0.
    let zero = lit(&bytes(b"0"), &E);
    let text_if = |t: &Term| {
        app(&and(&V0, &call(TEXT, &one(DIGITS, &V1), &E)), &app(&and(&not(&V0), &zero), t))
    };
    let (l, r) = (read(&text_if(&V2)), if copies { text_if(&read(&V2)) } else { read(&V2) });
    p.prove_rule(&l, &r, &[(0, 1)]);
    let when = |t: &Term| and(&one(PLAIN_NUMBER, &V0), &tagged(t));
    let l = reader.read(&text(&V0), reader.number, &E);
    let r = subst(&after_it, &[(2, E)]);
    let r = if copies { app(&one(DECIMAL, &V0), &space(&r)) } else { r };
    p.prove(&when(&l), &when(&r), &[])
}

/// The bits of some characters.
fn bytes(text: &[u8]) -> String {
    text.iter().flat_map(|c| (0..8).map(move |i| if c >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// Names as a whole, if they are fine: one that a function or theorem is used by, and one that
/// is given. v0 is the name, v1 its number, v2 the text after it, and v3 the data.
struct Name {
    fact: Thm,
    /// Which lists it's from: that of functions, theorems, or all.
    list: usize,
    /// How many conditions of its own the fact has.
    conditions: usize,
    is_given: bool,
}

fn whole_names(p: &mut Prover, _: Strings, reader: &Reader) -> Vec<Name> {
    let spell = call(NAMES_SPELL, &V0, &lit("0", &E));
    let spelled = |next: u8| app(&spell, &lit(&bytes(&[next]), &V2));
    let data = reader.data(&V3);
    let read = |text: &Term, state: &str| reader.read(text, state, &data);
    let mut all = Vec::new();
    for (mark, list, next, from, to) in [
        (marks::CALL, 0, b' ', reader.at_word, reader.at_word),
        (marks::CALL, 0, b' ', reader.after_dot, reader.at_word),
        (marks::EQUATION, 0, b'@', reader.at_word, reader.other),
        (marks::THEOREM, 1, b' ', reader.at_word, reader.at_word),
    ] {
        let fine = [NAMES_FINE_FUNCTION, NAMES_FINE_THEOREM][list];
        let fine = |t: &Term| and(&one(fine, &V0), &tagged(t));
        let l = fine(&read(&spelled(next), from));
        if reader.gives != Gives::Marks {
            let then = read(&V2, to);
            let copied = app(&spell, &lit(&bytes(&[next]), &then));
            let r = fine(if reader.gives == Gives::Text { &copied } else { &then });
            all.push(Name { fact: p.prove(&l, &r, &[(0, 7)]), list, conditions: 1, is_given: false });
            continue;
        }
        let marked = |n: &Term| {
            let end = lit(&bytes(&[marks::END, next]), &read(&V2, to));
            lit(&bytes(&[mark]), &app(&one(MARKS_OF_NUMBER, n), &end))
        };
        let table = if list == 1 { after(&V3) } else { part(&V3) };
        let look_up = call(LIST_LOOK_UP, &V0, &table);
        let is_right = call(EQUAL, &look_up, &lit("1", &V1));
        // First it comes out with the number that looking it up gives.
        let t = p.prove(&l, &fine(&marked(&tail(&look_up))), &[(0, 7)]);
        let t = p.within(&and(&is_right, &HOLE), &t);
        // Then that is the right one.
        let same = p.replace();
        let same = p.inst(&same, &[(0, look_up.clone()), (1, lit("1", &V1))]);
        let inside = fine(&marked(&tail(&HOLE)));
        let same = inside_if(p, OR, &is_right, &look_up, &lit("1", &V1), &same, &inside);
        let t = p.trans(&t, &same);
        all.push(Name { fact: p.simplify(&t), list, conditions: 2, is_given: false });
    }
    let fine = |t: &Term| and(&one(NAMES_FINE, &V0), &tagged(t));
    let then = lit(&bytes(b" "), &read(&V2, reader.at_word));
    let r = match reader.gives {
        Gives::Marks => lit(&bytes(&[marks::GIVEN]), &then),
        Gives::Names => app(&as_item(&V0), &read(&V2, reader.at_word)),
        Gives::Text => app(&spell, &then),
    };
    let t = p.prove(&fine(&read(&spelled(b' '), reader.before_given)), &fine(&r), &[(0, 7)]);
    all.push(Name { fact: t, list: 2, conditions: 1, is_given: true });
    all
}

fn tail(t: &Term) -> Term {
    one(TAIL, t)
}

/// The fact about numbers for any number without zeros at its end.
pub fn any_number(p: &mut Prover, s: Strings, known: &[Thm]) -> Thm {
    // One that isn't 0 is something and then a 1. Here, v1 has the bit before v0, so that there
    // always is one.
    let bit = p.table(&[("0".into(), lit("0", &E)), ("1".into(), lit("1", &E))], &lit("0", &E));
    let bit = one(bit, &V1);
    let (zero, a_one) = (lit("0", &E), lit("1", &E));
    let before_last = p.define(|f| {
        let more = |b: &Term| app(&bit, &call(f, &V0, b));
        [E, more(&zero), more(&a_one)]
    });
    let ends_in_1 = p.define(|f| [one(STARTS1, &V1), call(f, &V0, &zero), call(f, &V0, &a_one)]);
    let ends_in_1 = call(ends_in_1, &V0, &V1);
    let number = app(&bit, &V0);
    let Tail::Call(ends, ..) = ends_in_1.tail else { unreachable!() };
    let is_plain = p.both(ends, &V1, &one(PLAIN_NUMBER, &number), &ends_in_1, &[(1, 1)]);
    let f = p.define(|f| {
        let more = |b: &Term| call(s.then, &call(f, &V0, b), &bit);
        [and(&one(STARTS1, &V1), &tagged(&yes())), more(&zero), more(&a_one)]
    });
    let split = app(&call(before_last, &V0, &V1), &yes());
    let l = and(&ends_in_1, &tagged(&split));
    let t = p.both(f, &V1, &l, &and(&ends_in_1, &tagged(&number)), &[(1, 1)]);
    let back = p.sym(&is_plain);
    p.rule(back);
    // So the fact holds for it, for either first bit.
    let [none, others] = known else { unreachable!() };
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    for b in [zero, a_one] {
        let t = p.inst(&t, &[(1, b.clone())]);
        let same = p.within(&one(TAIL, &HOLE), &t);
        let same = p.simplify(&same);
        // Both sides of the fact, for a number in the hole.
        let sides = [&others.l, &others.r].map(|t| {
            let ends = app(&V0, &yes());
            replace(t, &ends, &HOLE)
        });
        let number = Term { bits: b.bits.clone(), tail: Tail::Var(0) };
        let split = subst(&split, &[(1, b.clone())]);
        let plain = one(PLAIN_NUMBER, &number);
        let from = p.prove(&and(&plain, &split), &same.l, &[]);
        let to = p.prove(&and(&plain, &number), &same.r, &[]);
        let to = p.sym(&to);
        let same = p.trans(&from, &same);
        let same = p.trans(&same, &to);
        let [taken, marked] = sides.map(|side| {
            inside_if(p, OR, &plain, &split, &number, &same, &tagged(&side))
        });
        let taken = p.sym(&taken);
        let known = p.inst(others, &[(0, call(before_last, &V0, &b))]);
        let known = p.within(&and(&plain, &tagged(&HOLE)), &known);
        let between = p.prove(&taken.r, &known.l, &[]);
        let t = p.trans(&taken, &between);
        let t = p.trans(&t, &known);
        let between = p.prove(&t.r, &marked.l, &[]);
        let t = p.trans(&t, &between);
        let t = p.trans(&t, &marked);
        let t = p.simplify(&t);
        p.rule(t);
    }
    p.rule(none.clone());
    let when = |t: &Term| and(&one(PLAIN_NUMBER, &V0), &tagged(t));
    let ends = app(&V0, &yes());
    let [l, r] = [&others.l, &others.r].map(|t| when(&replace(t, &ends, &V0)));
    let t = p.prove(&l, &r, &[(0, 1)]);
    t
}

/// The same under some more conditions, after those that it has: v4, v5, v21 and so on.
fn under_more(p: &mut Prover, t: &Thm, count: usize) -> Thm {
    let others = &[4, 5, 21, 22][..count];
    let more = |t: &Term| others.iter().rfold(t.clone(), |t, c| and(&Term::var(*c), &t));
    // What is after the conditions, and those.
    fn split(t: &Term) -> (Vec<Term>, Term) {
        match &t.tail {
            Tail::Call(0, c, rest) if t.bits.is_empty() => {
                let (mut all, last) = split(rest);
                all.insert(0, c.as_ref().clone());
                (all, last)
            }
            _ => (Vec::new(), t.clone()),
        }
    }
    let (conditions, _) = split(&t.l);
    let vars: Vec<_> = (6..).map(Term::var).take(conditions.len()).collect();
    let own = 6..6 + conditions.len() as u32;
    let splits: Vec<_> = others.iter().copied().chain(own).map(|x| (x, 1)).collect();
    let all = |t: &Term| vars.iter().rfold(t.clone(), |t, c| and(c, &t));
    // It doesn't matter in which order they are.
    let moved = |p: &mut Prover, rest: &Term| {
        let t = p.prove(&all(&more(&V0)), &more(&all(&V0)), &splits);
        let mut with: Vec<_> = (6..).zip(conditions.iter().cloned()).collect();
        with.push((0, rest.clone()));
        p.inst(&t, &with)
    };
    let (from, to) = (moved(p, &split(&t.l).1), moved(p, &split(&t.r).1));
    let t = p.within(&more(&HOLE), t);
    let t = p.trans(&from, &t);
    let to = p.sym(&to);
    p.trans(&t, &to)
}

/// `l = r` for terms that only differ in their conditions: these have to be the same ones, in
/// any order and number. What comes after them is the same, or simplifies to that.
pub fn same_conditions(p: &mut Prover, l: &Term, r: &Term, conditions: &[&Term]) -> Thm {
    // The conditions of a term, in order, and what is after them.
    fn split(t: &Term, conditions: &[&Term], all: &mut Vec<Term>) -> Term {
        match &t.tail {
            Tail::Call(0, c, rest) if t.bits.is_empty() => {
                if conditions.contains(&c.as_ref()) {
                    all.push(c.as_ref().clone());
                    return split(rest, conditions, all);
                }
                // Some of them together.
                let mut some = Vec::new();
                let last = split(c, conditions, &mut some);
                if !some.is_empty() && (last == yes() || conditions.contains(&&last)) {
                    all.extend(some);
                    if last != yes() {
                        all.push(last);
                    }
                    return split(rest, conditions, all);
                }
            }
            _ => {}
        }
        t.clone()
    }
    let (mut of_l, mut of_r) = (Vec::new(), Vec::new());
    let last = split(l, conditions, &mut of_l);
    let last_of_r = split(r, conditions, &mut of_r);
    let all = |c: &[Term], t: &Term| c.iter().rfold(t.clone(), |t, c| and(c, &t));

    // Two can be swapped, and one that is there twice is only needed once.
    let twice = p.prove(&and(&V0, &and(&V0, &V1)), &and(&V0, &V1), &[(0, 1)]);
    let swap = p.prove(&and(&V0, &and(&V1, &V2)), &and(&V1, &and(&V0, &V2)), &[(0, 1), (1, 1)]);
    // `and c (all of some, then t)` is the same with c after n of them.
    let inside = |p: &mut Prover, c: &Term, some: &[Term], t: &Term| {
        let mut done: Option<Thm> = None;
        for n in 0..some.len() {
            let rest = all(&some[n + 1..], t);
            let step = p.inst(&swap, &[(0, c.clone()), (1, some[n].clone()), (2, rest)]);
            let step = p.within(&all(&some[..n], &HOLE), &step);
            done = Some(match done {
                Some(done) => p.trans(&done, &step),
                None => step,
            });
        }
        done
    };
    let then = |p: &mut Prover, a: Option<Thm>, b: Thm| match a {
        Some(a) => p.trans(&a, &b),
        None => b,
    };
    // First, those of r come before all of l, one after the other, from the last one.
    let mut now = p.prove(l, &all(&of_l, &last), &[]);
    for n in (0..of_r.len()).rev() {
        let c = &of_r[n];
        let mut some = of_r[n + 1..].to_vec();
        some.extend(of_l.iter().cloned());
        // It's among those of l, and is there twice after that.
        let place = of_r.len() - 1 - n + of_l.iter().position(|x| x == c).expect("it's in both");
        let moved = inside(p, c, &some[..place], &all(&some[place..], &last));
        let once = p.inst(&twice, &[(0, c.clone()), (1, all(&some[place + 1..], &last))]);
        let once = p.within(&all(&some[..place], &HOLE), &once);
        let added = then(p, moved, once);
        let added = p.sym(&added);
        now = p.trans(&now, &added);
    }
    // Then those of l aren't needed after them.
    for n in 0..of_l.len() {
        let (c, rest) = (&of_l[n], all(&of_l[n + 1..], &last));
        let place = of_r.iter().position(|x| x == c).expect("it's in both");
        let moved = inside(p, c, &of_r[place + 1..], &rest);
        let after = all(&of_r[place + 1..], &rest);
        let once = p.inst(&twice, &[(0, c.clone()), (1, after)]);
        let step = match moved {
            Some(moved) => {
                let moved = p.sym(&moved);
                let moved = p.within(&and(c, &HOLE), &moved);
                p.trans(&moved, &once)
            }
            None => once,
        };
        let step = p.within(&all(&of_r[..place], &HOLE), &step);
        now = p.trans(&now, &step);
    }
    if last != last_of_r {
        let same = p.prove(&last, &last_of_r, &[]);
        let same = p.within(&all(&of_r, &HOLE), &same);
        now = p.trans(&now, &same);
    }
    let end = p.prove(&now.r, r, &[]);
    p.trans(&now, &end)
}

/// What the lists are: all names, then those of functions, and then those of theorems.
struct Lists {
    all: Term,
    functions: Term,
    theorems: Term,
}

fn lists_in(x: &Term) -> Lists {
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    Lists { all: part(x), functions: part(&after(x)), theorems: after(&after(x)) }
}

/// The tables for those, as `parse` has them.
fn tables_for(s: Strings, x: &Term) -> Term {
    let lists = lists_in(x);
    s.pair(&one(LIST_TABLE_FOR, &lists.functions), &one(LIST_TABLE_FOR, &lists.theorems))
}

/// The facts about whole names, if all lists are fine and there is a name: for one that is used,
/// and for one that is given, after each keyword. v4 and v5 are more conditions.
fn with_lists(p: &mut Prover, s: Strings, reader: &Reader, names: &[Name], known: &[Thm]) -> Vec<Thm> {
    // The lists. Other numbers are for what the steps below need.
    let x = Term::var(20);
    let lists = lists_in(&x);
    let fine = one(LISTS_ARE_FINE, &x);
    let parts = [
        one(LIST_ALL_DIFFERENT, &lists.functions), one(LIST_ALL_DIFFERENT, &lists.theorems),
        one(NAMES_ALL_FUNCTIONS, &lists.functions), one(NAMES_ALL_THEOREMS, &lists.theorems),
    ];
    let all_parts = parts[..3].iter().rfold(parts[3].clone(), |t, c| and(c, &t));
    let is_parts = p.prove(&fine, &all_parts, &[(20, 1)]);
    let [_, _, back, of_functions, of_theorems, _] = known else { unreachable!() };
    let table = p.prove(&one(LIST_TABLE_FOR, &V1), &s.pair(&one(LIST_TABLE, &V1), &V1), &[(1, 1)]);
    let mut all = Vec::new();
    for name in names {
        if name.is_given {
            // This one only has to be fine by itself. It has four more conditions after that.
            let given = under_more(p, &name.fact, 4);
            if matches!(reader.gives, Gives::Names) {
                all.push(given);
                continue;
            }
            for keyword in ["define ", "rewrite ", "induct "] {
                let keyword = lit(&bytes(keyword.as_bytes()), &E);
                let t = p.within(&call(s.then, &HOLE, &keyword), &given);
                all.push(p.simplify(&t));
            }
            continue;
        }
        let k = name.list;
        let list = [&lists.functions, &lists.theorems][k];
        let of = [of_functions, of_theorems][k];
        let item = call(LIST_ITEM, &V1, list);
        let plain = one(PLAIN_NUMBER, &V1);
        // What is known of this name.
        let name_is_fine = one([NAMES_FINE_FUNCTION, NAMES_FINE_THEOREM][k], &item);
        let of = p.inst(of, &[(0, V1), (1, list.clone())]);
        let found = call(EQUAL, &call(LIST_LOOK_UP, &item, &one(LIST_TABLE_FOR, list)), &lit("1", &V1));
        let used = and(&plain, &item);
        // Only for marks does it matter that looking it up gives its number.
        let is_looked_up = name.conditions == 2;
        let known_here = used;
        let right = if is_looked_up { and(&found, &name_is_fine) } else { name_is_fine.clone() };
        let atoms: Vec<&Term> = parts.iter().chain([&found, &name_is_fine, &plain, &item]).collect();
        let is = |t: &Term| and(&all_parts, &and(&known_here, &and(t, &yes())));
        // It's fine, since all are.
        let others = and(&all_parts, &plain);
        let of = p.within(&and(&others, &HOLE), &of);
        let from = same_conditions(p, &is(&name_is_fine), &of.l, &atoms);
        let to = same_conditions(p, &of.r, &is(&yes()), &atoms);
        let t = p.trans(&from, &of);
        let mut is_right = p.trans(&t, &to);
        if is_looked_up {
            // And looking it up gives its number, since all are different.
            let back = p.inst(back, &[(0, V1), (1, list.clone())]);
            let table = p.inst(&table, &[(1, list.clone())]);
            let to_table = replace(&back.l, &table.r, &HOLE);
            let t = p.within(&to_table, &table);
            let back = p.trans(&t, &back);
            let back = p.within(&and(&all_parts, &and(&name_is_fine, &and(&HOLE, &yes()))), &back);
            let from = same_conditions(p, &is(&right), &back.l, &atoms);
            let to = same_conditions(p, &back.r, &is(&name_is_fine), &atoms);
            let t = p.trans(&from, &back);
            let t = p.trans(&t, &to);
            is_right = p.trans(&t, &is_right);
        }
        // In terms of the function that says it of all lists.
        let condition = and(&fine, &known_here);
        let with = |t: &Term| and(&and(&HOLE, &known_here), &and(t, &yes()));
        let from = p.within(&with(&right), &is_parts);
        let between = same_conditions(p, &from.r, &is_right.l, &atoms);
        let t = p.trans(&from, &between);
        let t = p.trans(&t, &is_right);
        let to = p.within(&with(&yes()), &is_parts);
        let between = same_conditions(p, &t.r, &to.r, &atoms);
        let t = p.trans(&t, &between);
        let to = p.sym(&to);
        let is_right = p.trans(&t, &to);

        // So the fact about the name holds without that condition.
        let conditions = name.conditions;
        let name = p.inst(&name.fact, &[(0, item.clone()), (3, tables_for(s, &x))]);
        let name = p.simplify(&name);
        let name = under_more(p, &name, 2);
        let rest = |t: &Term| {
            // After its own conditions, one or two.
            let mut t = t.clone();
            for _ in 0..conditions {
                let Tail::Call(_, _, rest) = &t.tail else { unreachable!() };
                t = rest.as_ref().clone();
            }
            t
        };
        let mut without = |t: &Term| {
            let (a, b) = (and(&right, &yes()), and(&yes(), &yes()));
            inside_if(p, OR, &condition, &a, &b, &is_right, &and(&HOLE, &rest(t)))
        };
        let (from, to) = (without(&name.l), without(&name.r));
        let from = p.sym(&from);
        let name = p.within(&and(&condition, &HOLE), &name);
        let between = p.prove(&from.r, &name.l, &[]);
        let t = p.trans(&from, &between);
        let t = p.trans(&t, &name);
        let between = p.prove(&t.r, &to.l, &[]);
        let t = p.trans(&t, &between);
        let t = p.trans(&t, &to);
        let t = p.simplify(&t);
        all.push(t);
    }
    all
}

/// Where a reader is.
#[derive(Clone, Copy)]
enum At {
    Word,
    AfterDot,
    Bits,
    Other,
    Number,
}

/// For what the printer has on top of its stack: the state of `put_in`, where a reader is, and
/// the mark that `take_out` still holds back until it has all of the number.
const AT: &[(&str, &str, At, Option<u8>)] = &[
    ("Cmd", OUTSIDE, At::Word, None), ("Cmd0", OUTSIDE, At::Word, None), ("Cmd1", OUTSIDE, At::Word, None),
    ("Term", OUTSIDE, At::Word, None), ("Term0", OUTSIDE, At::Word, None), ("Term1", OUTSIDE, At::Word, None),
    ("Bit", OUTSIDE, At::Word, None), ("Paren", OUTSIDE, At::Word, None),
    ("Rest", OUTSIDE, At::Bits, None), ("Rest0", OUTSIDE, At::Bits, None), ("Rest1", OUTSIDE, At::Bits, None),
    ("RestBit", OUTSIDE, At::Bits, None), ("RestParen", OUTSIDE, At::Bits, None),
    ("VarM", "100", At::Number, Some(marks::NUMBER)), ("VarD", "100", At::Number, Some(marks::NUMBER)),
    ("CallM", "001", At::Word, Some(marks::CALL)), ("CallD", "001", At::Word, Some(marks::CALL)),
    ("RestCallM", "001", At::AfterDot, Some(marks::CALL)), ("RestCallD", "001", At::AfterDot, Some(marks::CALL)),
    ("EqnM", "010", At::Word, Some(marks::EQUATION)), ("EqnD", "010", At::Word, Some(marks::EQUATION)),
    ("ThmM", "011", At::Word, Some(marks::THEOREM)), ("ThmD", "011", At::Word, Some(marks::THEOREM)),
    ("Fact", OUTSIDE, At::Word, None), ("Eqn", OUTSIDE, At::Word, None),
    ("Case", OUTSIDE, At::Other, None), ("Case1", OUTSIDE, At::Other, None),
    ("PathS", OUTSIDE, At::Word, None), ("PathS0", OUTSIDE, At::Word, None), ("PathS1", OUTSIDE, At::Word, None),
    ("Path", OUTSIDE, At::Other, None), ("Path0", OUTSIDE, At::Other, None), ("Path1", OUTSIDE, At::Other, None),
    ("How", OUTSIDE, At::Word, None),
];

type Row = (&'static str, &'static str, At, Option<u8>);

/// Taking out what was put in, over a whole text that the printer writes.
///
/// Or something else about it.
fn whole_text(
    p: &mut Prover, s: Strings, reader: &Reader, commands: u32, about: About,
) -> Thm {
    let is_marks = reader.gives == Gives::Marks;
    let state_at = |at: At| match at {
        At::Word => reader.at_word,
        At::AfterDot => reader.after_dot,
        At::Bits => reader.bits,
        At::Other => reader.other,
        At::Number => reader.number,
    };
    // The state of the induction starts with what is on top of the printer's stack. Then come
    // the number so far, the last bit first, how many names were given, the rest of the stack,
    // and the lists, which stay the same.
    let four = |z: &Term, given: &Term, rest: &Term, lists: &Term| {
        s.pair(z, &s.pair(given, &s.pair(rest, lists)))
    };
    let rows = |f: &dyn Fn(&str, Option<&Row>) -> Term| -> Vec<_> {
        // Everything else is like a mistake, so that the proof doesn't have to look at each.
        let of_mistake = (MISTAKE.to_string(), f(MISTAKE, None));
        AT.iter().map(|row| {
            let key = code(PRINTER, row.0);
            let t = f(&key, Some(row));
            (key, t)
        }).chain([of_mistake]).collect()
    };
    let (z, given) = (part(&V0), part(&after(&V0)));
    let (rest, lists) = (part(&after(&after(&V0))), after(&after(&after(&V0))));
    let nothing = |t: &Term| subst(t, &[(0, E)]);
    let table = |p: &mut Prover, f: &dyn Fn(&str, Option<&Row>) -> Term| {
        let f = p.table(&rows(f), &nothing(&f(MISTAKE, None)));
        one(f, &V1)
    };
    let q = table(p, &|key, _| lit(key, &rest));
    let count = table(p, &|_, _| given.clone());
    let all_lists = table(p, &|_, _| lists.clone());
    let put_state = table(p, &|_, at| match at {
        Some((_, state, _, Some(_))) => lit(&format!("{FIRST_BIT}{state}"), &s.pair(&z, &E)),
        _ => lit(&format!("{FIRST_BIT}{OUTSIDE}0"), &E),
    });
    let take_state = table(p, &|_, at| {
        lit(&format!("{FIRST_BIT}{}", at.map_or(reader.at_word, |(_, _, at, _)| state_at(*at))), &E)
    });
    let held = table(p, &|_, at| match at {
        Some((.., Some(mark))) if is_marks => lit(&bytes(&[*mark]), &one(MARKS_OF_NUMBER, &call(REVAPP, &z, &E))),
        _ => E,
    });
    let put_in = |text: &Term, q: &Term| call(MARKS_PUT_IN, text, q);
    let read = |text: &Term, q: &Term| call(reader.f, text, q);
    let missing = |text: &Term, q: &Term| call(MARKS_MISSING, text, q);
    let outside = |rest: &Term| lit(&format!("{FIRST_BIT}{OUTSIDE}0"), rest);
    let at_word = |rest: &Term| lit(&format!("{FIRST_BIT}{}", reader.at_word), rest);

    // The `)` after a word stay as they are.
    let copies_them = !matches!(reader.gives, Gives::Names);
    for (go, is_reader, copies) in [
        (MARKS_PUT_IN, false, true), (reader.f, true, copies_them), (MARKS_MISSING, false, false),
    ] {
        let end = |t: &Term, q: &Term| call(go, t, &if is_reader { at_word(&reader.data(q)) } else { outside(q) });
        // v1 is the text after them, and then the names.
        let (text, q) = (part(&V1), after(&V1));
        let f = p.define(|f| {
            let more = call(f, &V0, &V1);
            [end(&text, &q), end(&text, &q), if copies { lit(&bytes(b") "), &more) } else { more }]
        });
        let l = end(&app(&one(CLOSE, &V0), &V1), &V2);
        let r = end(&V1, &V2);
        let r = if copies { app(&one(CLOSE, &V0), &r) } else { r };
        p.both_rule(f, &s.pair(&V1, &V2), &l, &r, &[]);
    }
    // Marks for the bits of a number that has one more.
    for b in ["0", "1"] {
        let mark = lit(&bytes(&[if b == "0" { marks::BIT_0 } else { marks::BIT_1 }]), &E);
        let f = p.define(|f| {
            let more = |c: u8| lit(&bytes(&[c]), &call(f, &V0, &V1));
            [mark.clone(), more(marks::BIT_0), more(marks::BIT_1)]
        });
        let l = one(MARKS_OF_NUMBER, &app(&V0, &lit(b, &E)));
        p.both_rule(f, &V1, &l, &app(&one(MARKS_OF_NUMBER, &V0), &mark), &[]);
    }

    // What was below something on the printer's stack is on top then. It isn't known what that
    // is, but it's something that waits, so all states are those for the start of a word.
    let whole = |f: &dyn Fn(&str) -> Term| -> Vec<_> {
        (0..1 << WIDTH).map(|n| format!("{n:0WIDTH$b}")).map(|key| { let t = f(&key); (key, t) }).collect()
    };
    let head = p.table(&whole(&|key| lit(key, &E)), &E);
    let below = p.table(&whole(&|_| V0), &E);
    for f in [WAITING, AT_COMMAND, THEN_EQUATION] {
        let top = one(f, &V0);
        let new = app(&one(head, &top), &four(&E, &V1, &one(below, &top), &V2));
        for (part, is) in [
            (&q, top.clone()), (&count, V1), (&all_lists, V2), (&put_state, outside(&E)),
            (&take_state, at_word(&E)), (&held, E),
        ] {
            let new = p.simp(&subst(part, &[(1, new.clone())])).r.as_ref().clone();
            p.prove_rule(&new, &is, &[(0, 7)]);
        }
    }
    // After a mistake, nothing comes any more.
    let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
    for f in [NAMED_RUN, RUN_ENDS].into_iter().chain((commands != 0).then_some(commands)) {
        p.both_rule(nothing, &E, &call(f, &V0, &lit(MISTAKE, &E)), &E, &[]);
    }
    // For each step: what has to be right, what comes out, and the next state.
    let number = call(REVAPP, &z, &E);
    let of = match about {
        About::Lists(others) => lists_in(&(others.from)(&lists)),
        _ => lists_in(&lists),
    };
    let used = |list: &Term| and(&one(PLAIN_NUMBER, &number), &call(LIST_ITEM, &number, list));
    let has_name = call(LIST_ITEM, &given, &of.all);
    let mut given_names = Vec::new();
    let (mut right, mut out, mut next) = (Vec::new(), Vec::new(), Vec::new());
    for (at, _, _, held_back) in AT {
        for b in ["0", "1"] {
            let key = format!("{b}{}", code(PRINTER, at));
            // What the printer does, with the rest of its stack as v3.
            let now = lit(&key, &V3);
            let [say, then] = [RUN_SAY, RUN_NEXT].map(|f| p.simp(&one(f, &now)).r.as_ref().clone());
            let with_rest = |t: &Term| subst(t, &[(3, rest.clone())]);
            let gives = matches!((*at, b), ("Cmd0", _) | ("Cmd1", "0"));
            let ends = at.ends_with('M') && b == "0";
            right.push((key.clone(), match (*at, ends) {
                ("VarM", true) => one(PLAIN_NUMBER, &number),
                ("CallM" | "RestCallM" | "EqnM", true) => used(&of.functions),
                ("ThmM", true) => used(&of.theorems),
                _ => yes(),
            }));
            given_names.push((key.clone(), if gives { one(NAMES_FINE, &has_name) } else { yes() }));
            // A mark for a number is held back until that is complete, and then all of it comes.
            let held_now = held_back.filter(|_| is_marks).map(|mark| {
                lit(&bytes(&[mark]), &one(MARKS_OF_NUMBER, &number))
            });
            let is_bit = at.ends_with('D');
            let starts = |t: &Term| t.bits.len() >= WIDTH && {
                let top: String = t.bits[..WIDTH].iter().map(|b| if *b { '1' } else { '0' }).collect();
                is_marks && held_back.is_none() && AT.iter().any(|(at, .., mark)| mark.is_some() && code(PRINTER, at) == top)
            };
            // The text itself, with the names and numbers in place of the marks for them.
            let name = |list: &Term| call(NAMES_SPELL, &call(LIST_ITEM, &number, list), &lit("0", &E));
            let mut itself = with_rest(&Term { bits: Vec::new(), tail: say.tail.clone() });
            for byte in say.bits.chunks(8).rev() {
                let byte = byte.iter().rev().fold(0, |n, b| n << 1 | u8::from(*b));
                itself = match byte {
                    marks::GIVEN => app(&call(NAMES_SPELL, &has_name, &lit("0", &E)), &itself),
                    marks::END => app(&match *at {
                        "VarM" => one(DECIMAL, &number),
                        "ThmM" => name(&of.theorems),
                        _ => name(&of.functions),
                    }, &itself),
                    marks::CALL..marks::END => itself,
                    _ => lit(&bytes(&[byte]), &itself),
                };
            }
            out.push((key.clone(), match &held_now {
                _ if reader.gives == Gives::Text => itself,
                _ if !is_marks => if gives { as_item(&has_name) } else { E },
                Some(held) if ends => app(held, &with_rest(&say)),
                Some(_) => E,
                // The last thing that it says is the mark.
                None if starts(&then) => {
                    let all: String = say.bits.iter().map(|b| if *b { '1' } else { '0' }).collect();
                    lit(&all[..all.len() - 8], &E)
                }
                None => with_rest(&say),
            }));
            let number = if is_bit { lit(b, &z) } else if at.ends_with('M') && !ends { z.clone() } else { E };
            let count = if gives { one(SUCC, &given) } else { given.clone() };
            let (top, more) = if then.bits.len() >= WIDTH {
                let bits: String = then.bits.iter().map(|b| if *b { '1' } else { '0' }).collect();
                // After a mistake, nothing is left.
                let rest = if then.tail == E.tail { E } else { rest.clone() };
                let tail = lit(&bits[WIDTH..], &rest);
                (lit(&bits[..WIDTH], &E), tail)
            } else {
                (one(head, &with_rest(&then)), one(below, &with_rest(&then)))
            };
            next.push((key, app(&top, &four(&number, &count, &more, &lists))));
        }
    }
    let mistake = lit(MISTAKE, &four(&E, &E, &E, &E));
    if let About::OnlyMarks(plain) = about {
        // For each mark, `missing` says if the name isn't there.
        let gives: Vec<_> = right.iter().map(|(key, right)| {
            (key.clone(), if *right == yes() { E } else { not(right) })
        }).collect();
        let (gives, next) = (p.table(&gives, &E), p.table(&next, &mistake));
        let f = p.define(|f| {
            let step = |b: &str| {
                let key = lit(b, &V1);
                app(&one(gives, &key), &call(f, &V0, &one(next, &key)))
            };
            [E, step("0"), step("1")]
        });
        let state = app(&put_state, &s.pair(&count, &all_lists));
        let l = missing(&call(NAMED_RUN, &V0, &q), &state);
        let r = missing(&call(COPY_MARKS, &V0, &plain(&q)), &state);
        p.both_rule(nothing, &E, &call(COPY_MARKS, &V0, &lit(MISTAKE, &E)), &E, &[]);
        let t = p.both(f, &V1, &l, &r, &[(1, 7)]);
        let start = lit(&code(PRINTER, "Cmd"), &four(&E, &E, &lit("0", &E), &V1));
        let t = p.inst(&t, &[(1, start)]);
        return p.simplify(&t);
    }
    if let About::Lists(others) = about {
        p.prove_rule(&and(&not(&not(&V0)), &V1), &and(&V0, &V1), &[(0, 1)]);
        p.prove_rule(&not(&app(&V0, &V1)), &and(&not(&V0), &not(&V1)), &[(0, 1)]);
        let once = |t: &Term| and(&V0, &and(&V1, t));
        p.prove_rule(&once(&and(&V0, &V2)), &once(&V2), &[(0, 1)]);
        let twice = |t: &Term| and(&V0, &and(&V1, &and(&V2, t)));
        p.prove_rule(&twice(&and(&V0, &V3)), &twice(&V3), &[(0, 1)]);
        // What is known, with another condition in between.
        let swap = p.prove(&and(&V0, &and(&V1, &V2)), &and(&V1, &and(&V0, &V2)), &[(0, 1), (1, 1)]);
        for t in others.known {
            let (Tail::Call(_, has, both), Tail::Call(_, _, rest)) = (&t.l.tail, &t.r.tail) else {
                unreachable!()
            };
            let mut swapped = |x: &Term| p.inst(&swap, &[(0, (**has).clone()), (1, V3), (2, x.clone())]);
            let (from, to) = (swapped(both), swapped(rest));
            let t2 = p.within(&and(&V3, &HOLE), t);
            let t2 = p.trans(&from, &t2);
            let to = p.sym(&to);
            let t2 = p.trans(&t2, &to);
            p.rule(t2);
        }
        let (right, next) = (p.table(&right, &yes()), p.table(&next, &mistake));
        let f = p.define(|f| {
            let step = |b: &str| {
                let key = lit(b, &V1);
                and(&one(right, &key), &call(f, &V0, &one(next, &key)))
            };
            [yes(), step("0"), step("1")]
        });
        let text = call(NAMED_RUN, &V0, &q);
        let none = |lists: &Term| not(&missing(&text, &app(&put_state, &s.pair(&count, lists))));
        let first = none(&(others.from)(&all_lists));
        let l = and(&first, &and(&none(&(others.to)(&all_lists)), &yes()));
        let t = p.both(f, &V1, &l, &and(&first, &yes()), &[(1, 7)]);
        let start = lit(&code(PRINTER, "Cmd"), &four(&E, &E, &lit("0", &E), &V1));
        let t = p.inst(&t, &[(1, start)]);
        return p.simplify(&t);
    }
    let (right, out, next) = (p.table(&right, &yes()), p.table(&out, &E), p.table(&next, &mistake));
    let given = p.table(&given_names, &yes());
    let ends = |x: &Term| call(RUN_ENDS, x, &q);
    let fine = one(LISTS_ARE_FINE, &all_lists);
    // There is a fine name for each command that is still to come.
    let still_fine = |x: &Term, state: &Term| {
        let at = |t: &Term| subst(t, &[(1, state.clone())]);
        let names = s.pair(&at(&count), &lists_in(&at(&all_lists)).all);
        call(NAMES_EACH_FINE, &call(commands, x, &at(&q)), &names)
    };
    // It doesn't matter if something is said twice.
    let later = |t: &Term| and(&V0, &and(&V1, t));
    p.prove_rule(&later(&and(&V0, &V2)), &later(&V2), &[(0, 1)]);
    p.prove_rule(&later(&and(&V2, &and(&V0, &V3))), &later(&and(&V2, &V3)), &[(0, 1)]);
    let later = |t: &Term| later(&and(&V2, &and(&V3, t)));
    p.prove_rule(&later(&and(&V0, &V4)), &later(&V4), &[(0, 1)]);
    let f = p.define(|f| {
        let step = |b: &str| {
            let key = lit(b, &V1);
            let more = call(s.then, &call(f, &V0, &one(next, &key)), &one(out, &key));
            let later = still_fine(&V0, &one(next, &key));
            and(&one(given, &key), &and(&later, &and(&fine, &and(&one(right, &key), &more))))
        };
        [and(&fine, &and(&ends(&E), &tagged(&E))), step("0"), step("1")]
    });
    let text = call(NAMED_RUN, &V0, &q);
    let is_right = not(&missing(&text, &app(&put_state, &s.pair(&count, &all_lists))));
    let when = |t: &Term| {
        let t = and(&fine, &and(&is_right, &and(&ends(&V0), &tagged(t))));
        and(&still_fine(&V0, &V1), &t)
    };
    p.prove_rule(&and(&not(&not(&V0)), &V1), &and(&V0, &V1), &[(0, 1)]);
    p.prove_rule(&not(&app(&V0, &V1)), &and(&not(&V0), &not(&V1)), &[(0, 1)]);
    let printed = put_in(&text, &app(&put_state, &s.pair(&count, &all_lists)));
    let l = when(&read(&printed, &app(&take_state, &reader.data(&tables_for(s, &all_lists)))));
    let r = when(&match reader.gives {
        Gives::Marks => app(&held, &text),
        Gives::Names => {
            let names = s.pair(&count, &lists_in(&all_lists).all);
            call(NAMES_IN_ORDER, &call(commands, &V0, &q), &names)
        }
        Gives::Text => printed,
    });
    let t = p.both(f, &V1, &l, &r, &[(1, 7)]);
    // At the start of a program, v0, whose lists are v1.
    let start = lit(&code(PRINTER, "Cmd"), &four(&E, &E, &lit("0", &E), &V1));
    let t = p.inst(&t, &[(1, start)]);
    let t = p.simplify(&t);
    t
}

/// A term with another one in place of some part of it, wherever that is.
pub fn replace(t: &Term, part: &Term, by: &Term) -> Term {
    // It may come after some bits.
    if t.bits.ends_with(&part.bits) && t.tail == part.tail {
        let before = t.bits.len() - part.bits.len();
        return by.clone().after(t.bits[..before].iter().copied());
    }
    match &t.tail {
        Tail::Call(f, a, b) => {
            call(*f, &replace(a, part, by), &replace(b, part, by)).after(t.bits.iter().copied())
        }
        _ => t.clone(),
    }
}
