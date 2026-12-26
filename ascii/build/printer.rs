//! The generator for `printer.bloop`, the second part of the Bloop printer
//! that defines canonical ASCII, after `lib/decimal.bloop`. See
//! `lib/printer.md` for how the printer works.
//!
//! The printer reads a program one bit at a time. It keeps a stack of 5-bit
//! symbols, which say what the grammar expects next. For each input bit, the
//! symbol on top says what to print, and what to replace it with. `Rule` has
//! those two for every symbol and bit, and they are all there is to the format.

use crate::decimal::{AND, APPEND, DECIMAL, DROP, NOT, TAIL};
use crate::symbols::{INDEX_BITS, SYMBOL_BITS, SYMBOLS, Sym, Sym::*, stack_code};
use bloop::{Command, Term};
use std::collections::HashMap;

/// The first function number after `decimal.bloop`'s.
const FIRST: u32 = DECIMAL + 1;

/// A byte that never appears in canonical ASCII, printed at the end of the text
/// for a malformed program.
const ERROR_BYTE: &str = "00000000";

const E: Term = Term::e();
const V0: Term = Term::var(0);
const V1: Term = Term::var(1);

fn call(f: u32, a: Term, b: Term) -> Term {
    Term::call(f, a, b)
}

/// `bits`, then `rest`.
fn lit(bits: &str, rest: Term) -> Term {
    rest.after(bits.bytes().map(|b| match b {
        b'0' => false,
        b'1' => true,
        _ => panic!("invalid bit in {bits:?}"),
    }))
}

fn and(c: Term, x: Term) -> Term {
    call(AND, c, x)
}

fn not(c: Term) -> Term {
    call(NOT, c, E)
}

fn append(x: Term, y: Term) -> Term {
    call(APPEND, x, y)
}

/// ASCII text: each byte's bits, least significant first.
fn ascii(s: &str) -> String {
    s.bytes().flat_map(|b| (0..8).map(move |i| if b >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// `zero` or `one`, by the bit `b`.
fn pick<T>(b: bool, zero: T, one: T) -> T {
    if b { one } else { zero }
}

/// The definitions so far, numbered from `FIRST`.
#[derive(Default)]
struct Defs(Vec<Command>);

impl Defs {
    /// The number the next definition will get.
    fn next(&self) -> u32 {
        FIRST + self.0.len() as u32
    }

    fn define(&mut self, base: Term, step0: Term, step1: Term) -> u32 {
        self.0.push(Command::Define([base, step0, step1]));
        self.next() - 1
    }

    /// A function of its second argument: callers pass `e` first.
    fn define_param(&mut self, body: Term) -> u32 {
        self.define(body, E, E)
    }

    /// A recursive function, given its own number.
    fn define_rec(&mut self, bodies: impl FnOnce(u32) -> [Term; 3]) -> u32 {
        let [base, step0, step1] = bodies(self.next());
        self.define(base, step0, step1)
    }
}

/// The printer's helper functions, by number.
struct Helpers {
    starts0: u32,
    starts1: u32,
    equal: u32,
    revapp: u32,
    unpair: u32,
    after: u32,
    accok: u32,
}

impl Helpers {
    fn define(d: &mut Defs) -> Helpers {
        let tail = |x: Term| call(TAIL, x, E);
        // 1 if x starts with 0 (or 1), else e
        let starts0 = d.define(E, lit("1", E), E);
        let starts1 = d.define(E, E, lit("1", E));
        // 1 if x and p are the same string, else e
        let equal = d.define_rec(|n| {
            [not(V1), and(call(starts0, V1, E), call(n, V0, tail(V1))),
             and(call(starts1, V1, E), call(n, V0, tail(V1)))]
        });
        // x reversed, followed by p
        let revapp = d.define_rec(|n| [V1, call(n, V0, lit("0", V1)), call(n, V0, lit("1", V1))]);
        // The next two read an index code `(1 b)* 0`. There, p is e when the
        // next bit of the code is a marker (1 for another bit, 0 for the end),
        // and 1 when it is a bit.
        // unpair: the bits of an index code x, given p = e
        let unpair = d.define_rec(|n| {
            [E, and(V1, lit("0", call(n, V0, E))),
             append(and(V1, lit("1", E)), call(n, V0, not(V1)))]
        });
        // after: what follows an index code x, given p = e
        let after = d.define_rec(|n| {
            [E, append(and(V1, call(n, V0, E)), and(not(V1), V0)), call(n, V0, not(V1))]
        });
        // nonempty if the index code x is for a number that an index can be:
        // zero, or one with at most 32 bits, whose last bit is a 1. That bit
        // comes first here, after its marker.
        let too_long = call(DROP, lit(&"1".repeat(INDEX_BITS), E), call(unpair, V0, lit("1", E)));
        let accok = d.define(E, lit("1", E), and(call(starts1, V0, E), not(too_long)));
        Helpers { starts0, starts1, equal, revapp, unpair, after, accok }
    }

    /// What the printer does when it reads the bit `b` and `sym` is on top of
    /// the stack.
    fn rule(&self, sym: Sym, b: bool) -> Rule {
        // An index is kept on the stack after IdxM or IdxD, as the code of the
        // bits read so far, the last one first.
        let index = |text: &str, then: &[Sym]| Rule {
            text: lit(&ascii(text), E),
            next: lit(&format!("{}0{}", IdxM.code(), stack_code(then)), V0),
        };
        let digit = if b { "1" } else { "0" };
        match sym {
            // Between commands.
            Cmd => push(&[pick(b, Cmd0, Cmd1)]),
            Nl => say("\n", &[pick(b, Cmd0, Cmd1)]),
            Cmd0 if !b => say("define", &[TermF, TermF, TermF, Nl]),
            Cmd0 => say("rewrite", &[Fact, PathS, Just, Nl]),
            Cmd1 if !b => index("induct f", &[TermF, TermF, Fact, Fact, Fact, Nl]),
            Cmd1 => say("qed", &[Eqn, TermF, TermF, Nl]),
            // The start of a term, and the rest of one after its first bits.
            TermF => push(&[pick(b, TermF0, TermF1)]),
            TermF0 => if b { push(&[BitF]) } else { say(" e", &[]) },
            TermF1 => if b { index(" f", &[TermF, TermF]) } else { index(" v", &[]) },
            BitF => say(&format!(" {digit}"), &[TermR]),
            TermR => push(&[pick(b, TermR0, TermR1)]),
            TermR0 => if b { push(&[BitR]) } else { push(&[]) },
            TermR1 => if b { index(".f", &[TermF, TermF]) } else { index(".v", &[]) },
            BitR => say(digit, &[TermR]),
            // An index.
            IdxM if b => push(&[IdxD]),
            IdxM => {
                // It is complete. Print it in decimal, and go on with what is
                // below it, unless its last bit was a 0, or it is too long.
                let numeral = call(self.revapp, call(self.unpair, V0, E), E);
                let ok = || call(self.accok, V0, E);
                Rule {
                    text: call(DECIMAL, numeral, E),
                    next: append(and(ok(), call(self.after, V0, E)), and(not(ok()), error().next)),
                }
            }
            IdxD => Rule { text: E, next: lit(&format!("{}1{digit}", IdxM.code()), V0) },
            // Facts and equations.
            Fact => push(&[pick(b, TermF, Eqn)]),
            Eqn => if b { index(" t", &[]) } else { index(" f", &[Case]) },
            Case => if b { push(&[Case1]) } else { say("@e", &[]) },
            Case1 => say(&format!("@{digit}"), &[]),
            // The start of a path, and the rest of one after its first letter.
            PathS => push(&[pick(b, PathS0, PathS1)]),
            PathS0 => if b { say(" S", &[Path]) } else { error() }, // no empty paths
            PathS1 => say(pick(b, " A", " B"), &[Path]),
            Path => push(&[pick(b, Path0, Path1)]),
            Path0 => if b { say("S", &[Path]) } else { push(&[]) },
            Path1 => say(pick(b, "A", "B"), &[Path]),
            // The equation of a rewrite, if it has one.
            Just => if b { push(&[]) } else { push(&[Eqn]) },
            Err => error(),
        }
    }
}

/// What to print, and the new stack. In both, `v0` is the stack below the symbol.
struct Rule {
    text: Term,
    next: Term,
}

/// Prints `text`, and replaces the symbol with `syms`.
fn say(text: &str, syms: &[Sym]) -> Rule {
    Rule { text: lit(&ascii(text), E), next: lit(&stack_code(syms), V0) }
}

/// Replaces the symbol with `syms`.
fn push(syms: &[Sym]) -> Rule {
    say("", syms)
}

/// The bits so far can't start a program. That never changes, and the printer
/// prints the error byte at the end.
fn error() -> Rule {
    Rule { text: E, next: lit(&Err.code(), E) }
}

/// Defines a function that looks something up by the first bits of its
/// argument, which are `prefix` so far: `row` says what it is for each 6 bits,
/// the input bit and then the symbol on top of the stack. There is a function
/// for each prefix, except where there is only `other` to be found.
fn define_table(
    d: &mut Defs,
    known: &mut HashMap<String, u32>,
    prefix: &str,
    other: &Term,
    row: &impl Fn(&str) -> Term,
) -> Term {
    if prefix.len() == 1 + SYMBOL_BITS {
        return row(prefix);
    }
    let [zero, one] =
        ["0", "1"].map(|b| define_table(d, known, &format!("{prefix}{b}"), other, row));
    if zero == *other && one == *other {
        return other.clone();
    }
    // The same function may do for several prefixes.
    let same = format!("{other:?} {zero:?} {one:?}");
    let f = *known.entry(same).or_insert_with(|| d.define(other.clone(), zero, one));
    call(f, V0, E)
}

/// The printer's definitions, in function number order, and the numbers of the
/// functions that have names.
pub struct Printer {
    pub definitions: Vec<Command>,
    pub functions: Vec<(&'static str, u32)>,
}

pub fn generate() -> Printer {
    let mut d = Defs::default();
    let h = Helpers::define(&mut d);

    // say, next: given the input bit and then the stack, what to print, and the
    // new stack.
    let known = &mut HashMap::new();
    let rule = |key: &str| {
        let code = usize::from_str_radix(&key[1..], 2).unwrap();
        SYMBOLS.get(code).map_or_else(error, |&sym| h.rule(sym, key.starts_with('1')))
    };
    let mut table = |other: Term, row: &dyn Fn(&str) -> Term| {
        let whole = define_table(&mut d, known, "", &other, &row);
        let bloop::Tail::Call(f, ..) = whole.tail else { panic!("an empty table") };
        f
    };
    let say = table(E, &|key| rule(key).text);
    let next = table(error().next, &|key| rule(key).next);

    // final: at the end of a program, a line feed if the stack is just Nl,
    // nothing if it is just Cmd, and the error byte otherwise.
    let is = |sym: Sym| call(h.equal, V1, lit(&sym.code(), E));
    let final_ = d.define_param(append(
        and(is(Nl), lit(&ascii("\n"), E)),
        and(not(append(is(Nl), is(Cmd))), lit(ERROR_BYTE, E)),
    ));

    // run: the text for the bits x, given the stack.
    let run = d.define_rec(|n| {
        let go = |b| append(call(say, lit(b, V1), E), call(n, V0, call(next, lit(b, V1), E)));
        [call(final_, E, V1), go("0"), go("1")]
    });

    // print: the canonical ASCII text of a program x, which starts between
    // commands.
    let print = |x: Term| call(run, x, lit(&Cmd.code(), E));
    let print = d.define(print(E), print(lit("0", V0)), print(lit("1", V0)));

    let functions = vec![
        ("STARTS0", h.starts0),
        ("STARTS1", h.starts1),
        ("EQUAL", h.equal),
        ("REVAPP", h.revapp),
        ("UNPAIR", h.unpair),
        ("AFTER", h.after),
        ("ACCOK", h.accok),
        ("SAY", say),
        ("NEXT", next),
        ("FINAL", final_),
        ("RUN", run),
        ("PRINT", print),
    ];
    Printer { definitions: d.0, functions }
}
