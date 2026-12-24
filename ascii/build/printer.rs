//! The generator for `printer.bloop`, the second part of the Bloop printer
//! that defines canonical ASCII, after `lib/decimal.bloop`. See
//! `lib/printer.md` for how the printer works.
//!
//! The printer is a state machine over a program's bits. Its state is the
//! text to print next, as an index code `(1 b)* 0`, followed by a stack of
//! 5-bit symbols saying what the grammar expects next. Each input bit is
//! handled by a dispatch tree, one function per prefix of a symbol code,
//! whose leaves are the actions.

use std::fmt;

/// Functions from `decimal.bloop`.
const TAIL: u32 = 0;
const APPEND: u32 = 2;
const AND: u32 = 3;
const NOT: u32 = 4;
const DROP: u32 = 6;
const DECIMAL: u32 = 16;

/// The first function number after `decimal.bloop`'s.
const FIRST: u32 = 17;

/// A byte that never appears in canonical ASCII, printed for malformed programs.
const ERROR_BYTE: &str = "00000000";

/// A term, displayed in canonical ASCII.
#[derive(Clone)]
enum Term {
    E,
    Bits(String, Box<Term>),
    Var(u8),
    Call(u32, Box<Term>, Box<Term>),
}

use Term::{E, Var};

const V0: Term = Var(0);
const V1: Term = Var(1);

impl Term {
    /// Appends this term's atoms, after leading `bits`.
    fn atoms(&self, bits: &str, out: &mut Vec<String>) {
        let dotted = |name: String| if bits.is_empty() { name } else { format!("{bits}.{name}") };
        match self {
            E if bits.is_empty() => out.push("e".into()),
            E => out.push(bits.into()),
            Term::Bits(more, rest) => rest.atoms(&format!("{bits}{more}"), out),
            Var(x) => out.push(dotted(format!("v{x}"))),
            Term::Call(f, a, b) => {
                out.push(dotted(format!("f{f}")));
                a.atoms("", out);
                b.atoms("", out);
            }
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let mut atoms = Vec::new();
        self.atoms("", &mut atoms);
        f.write_str(&atoms.join(" "))
    }
}

fn call(f: u32, a: Term, b: Term) -> Term {
    Term::Call(f, Box::new(a), Box::new(b))
}

/// `bits`, then `rest`.
fn lit(bits: &str, rest: Term) -> Term {
    if bits.is_empty() { rest } else { Term::Bits(bits.into(), Box::new(rest)) }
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

/// Appends several terms.
fn concat<const N: usize>(parts: [Term; N]) -> Term {
    let mut parts: Vec<Term> = parts.into_iter().filter(|p| !matches!(p, E)).collect();
    let last = parts.pop().unwrap_or(E);
    parts.into_iter().rev().fold(last, |rest, p| append(p, rest))
}

/// ASCII text: each byte's bits, least significant first.
fn ascii(s: &str) -> String {
    s.bytes().flat_map(|b| (0..8).map(move |i| if b >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// The index code `(1 b)* 0` of some bits.
fn code_of(bits: &str) -> String {
    bits.chars().flat_map(|b| ['1', b]).chain(['0']).collect()
}

/// A result that prints `text`, then leaves only the error state.
fn error_state(text: &str) -> Term {
    lit(&format!("{}{}", code_of(text), Err.code()), E)
}

/// The stack symbols, whose 5-bit codes are their positions. `Err`, at
/// 00000, is also what an empty stack reads as.
#[derive(Clone, Copy)]
enum Sym {
    Err, Cmd, Cmd0, Cmd1, Nl,
    TermF, TermF0, TermF1, TermR, TermR0, TermR1, BitF, BitR,
    IdxM, IdxD, Fact, Eqn, Case, Case1,
    PathS, PathS0, PathS1, Path, Path0, Path1, Just,
}

use Sym::*;

const SYMBOLS: [Sym; 26] = [
    Err, Cmd, Cmd0, Cmd1, Nl, TermF, TermF0, TermF1, TermR, TermR0, TermR1, BitF, BitR,
    IdxM, IdxD, Fact, Eqn, Case, Case1, PathS, PathS0, PathS1, Path, Path0, Path1, Just,
];

impl Sym {
    fn code(self) -> String {
        format!("{:05b}", self as u8)
    }
}

/// `zero` or `one`, by the bit `b`.
fn pick<T>(b: bool, zero: T, one: T) -> T {
    if b { one } else { zero }
}

/// The definitions so far, numbered from `FIRST`.
#[derive(Default)]
struct Defs(Vec<[Term; 3]>);

impl Defs {
    /// The number the next definition will get.
    fn next(&self) -> u32 {
        FIRST + self.0.len() as u32
    }

    fn define(&mut self, base: Term, step0: Term, step1: Term) -> u32 {
        self.0.push([base, step0, step1]);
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
    take: u32,
    revapp: u32,
    pairs: u32,
    unpair: u32,
    after: u32,
    accok: u32,
}

impl Helpers {
    fn define(d: &mut Defs) -> Helpers {
        let tail = |x: Term| call(TAIL, x, E);
        // lead: x's first bit (0 if x is empty), followed by p
        let lead = d.define(lit("0", V1), lit("0", V1), lit("1", V1));
        // 1 if x starts with 0 (or 1), else e
        let starts0 = d.define(E, lit("1", E), E);
        let starts1 = d.define(E, E, lit("1", E));
        // 1 if x and p are the same string, else e
        let equal = d.define_rec(|n| {
            [not(V1), and(call(starts0, V1, E), call(n, V0, tail(V1))),
             and(call(starts1, V1, E), call(n, V0, tail(V1)))]
        });
        // the first |x| bits of p, padded with 0s
        let take = d.define_rec(|n| {
            let step = call(lead, V1, call(n, V0, tail(V1)));
            [E, step.clone(), step]
        });
        // x reversed, followed by p
        let revapp = d.define_rec(|n| [V1, call(n, V0, lit("0", V1)), call(n, V0, lit("1", V1))]);
        // the index code (1 b)* 0 of the bits x
        let pairs = d.define_rec(|n| {
            [lit("0", E), lit("10", call(n, V0, E)), lit("11", call(n, V0, E))]
        });
        // In unpair and after, p is e when the next bit of the code is a
        // marker (1 for another bit, 0 for the end), and 1 when it is a bit.
        // Each step makes exactly one recursive call: with strict evaluation,
        // a recursive call in both branches of a conditional would double
        // the work at every bit.
        // unpair: the bits of an index code x, given p = e
        let unpair = d.define_rec(|n| {
            [E, and(V1, lit("0", call(n, V0, E))),
             append(and(V1, lit("1", E)), call(n, V0, not(V1)))]
        });
        // after: what follows an index code x, given p = e
        let after = d.define_rec(|n| {
            [E, concat([and(V1, call(n, V0, E)), and(not(V1), V0)]), call(n, V0, not(V1))]
        });
        // nonempty if the index code p has no trailing 0
        let accok = d.define_param(append(call(starts0, V1, E), call(starts1, tail(V1), E)));
        Helpers { starts0, starts1, equal, take, revapp, pairs, unpair, after, accok }
    }

    /// The action for a symbol on input bit `b`. Inside an action, `v1` is
    /// the input bit followed by the stack below the symbol.
    fn action(&self, sym: Sym, b: bool) -> Term {
        let rest = || call(TAIL, V1, E);
        // Print `text`, then push `syms` (with `extra` bits after the first) onto the rest.
        let say = |text: &str, syms: &[Sym], extra: &str| {
            let codes: Vec<String> = syms.iter().map(|s| s.code()).collect();
            let (first, others) = codes.split_first().map_or(("", &[][..]), |(f, o)| (f, o));
            lit(&format!("{}{first}{extra}{}", code_of(&ascii(text)), others.concat()), rest())
        };
        let pop = |text: &str| say(text, &[], "");
        let push = |syms: &[Sym]| say("", syms, "");
        // Print `text`, then begin reading an index (an empty code after IdxM), then `then`.
        let index = |text: &str, then: &[Sym]| say(text, &[&[IdxM], then].concat(), "0");
        let error = || error_state(ERROR_BYTE);
        let digit = if b { "1" } else { "0" };
        match sym {
            Err => error_state(""),
            Cmd => push(&[pick(b, Cmd0, Cmd1)]),
            Nl => say("\n", &[pick(b, Cmd0, Cmd1)], ""),
            Cmd0 if !b => say("define", &[TermF, TermF, TermF, Nl], ""),
            Cmd0 => say("rewrite", &[Fact, PathS, Just, Nl], ""),
            Cmd1 if !b => index("induct f", &[TermF, TermF, Fact, Fact, Fact, Nl]),
            Cmd1 => say("qed", &[Eqn, TermF, TermF, Nl], ""),
            TermF => push(&[pick(b, TermF0, TermF1)]),
            TermF0 => if b { push(&[BitF]) } else { pop(" e") },
            TermF1 => if b { index(" f", &[TermF, TermF]) } else { index(" v", &[]) },
            TermR => push(&[pick(b, TermR0, TermR1)]),
            TermR0 => if b { push(&[BitR]) } else { pop("") },
            TermR1 => if b { index(".f", &[TermF, TermF]) } else { index(".v", &[]) },
            BitF => say(&format!(" {digit}"), &[TermR], ""),
            BitR => say(digit, &[TermR], ""),
            IdxM if b => push(&[IdxD]),
            IdxM => {
                // The index is complete, and its code is the rest. Print its
                // numeral in decimal, unless the code has a trailing 0.
                let ok = || call(self.accok, E, rest());
                let numeral = call(self.revapp, call(self.unpair, rest(), E), E);
                let decimal = call(self.pairs, call(DECIMAL, numeral, E), E);
                let good = append(decimal, call(self.after, rest(), E));
                concat([and(ok(), good), and(not(ok()), error())])
            }
            IdxD => say("", &[IdxM], &format!("1{digit}")),
            Fact => push(&[pick(b, TermF, Eqn)]),
            Eqn => if b { index(" t", &[]) } else { index(" f", &[Case]) },
            Case => if b { push(&[Case1]) } else { pop("@e") },
            Case1 => pop(&format!("@{digit}")),
            PathS => push(&[pick(b, PathS0, PathS1)]),
            PathS0 => if b { say(" S", &[Path], "") } else { error() }, // no empty paths
            PathS1 => say(pick(b, " A", " B"), &[Path], ""),
            Path => push(&[pick(b, Path0, Path1)]),
            Path0 => if b { say("S", &[Path], "") } else { pop("") },
            Path1 => say(pick(b, "A", "B"), &[Path], ""),
            Just => if b { pop("") } else { push(&[Eqn]) },
        }
    }

    /// A leaf of the dispatch tree: the action for the symbol with this code,
    /// on whichever bit comes first in `v1`. Unused codes act as errors.
    fn leaf(&self, code: usize) -> Term {
        let Some(&sym) = SYMBOLS.get(code) else {
            return error_state("");
        };
        concat([
            and(call(self.starts0, V1, E), self.action(sym, false)),
            and(call(self.starts1, V1, E), self.action(sym, true)),
        ])
    }
}

/// The text of `printer.bloop`: one `define` per line.
pub fn generate() -> String {
    let mut d = Defs::default();
    let h = Helpers::define(&mut d);

    // The dispatch tree: a function for each code prefix of length 4, 3, 2,
    // 1, and 0, children first. Those for length 4 hold the actions.
    let mut level: Vec<u32> = Vec::new();
    for len in (0..5).rev() {
        level = (0..1usize << len)
            .map(|i| {
                let [s0, s1] = [0, 1].map(|b| match level.get(2 * i + b) {
                    Some(&child) => call(child, V0, V1),
                    None => h.leaf(2 * i + b),
                });
                d.define(error_state(""), s0, s1)
            })
            .collect();
    }
    let dispatch = level[0];

    // final: at the end of a program, a line feed if the stack is just Nl,
    // nothing if it is just Cmd, and the error byte otherwise.
    let is = |sym: Sym| call(h.equal, V1, lit(&sym.code(), E));
    let final_ = d.define_param(concat([
        and(is(Nl), lit(&ascii("\n"), E)),
        and(not(append(is(Nl), is(Cmd))), lit(ERROR_BYTE, E)),
    ]));

    // run: print the pending text, then dispatch on the next bit: the top
    // symbol is the stack's first five bits, and the bit goes before the rest.
    let stack = || call(h.after, V1, E);
    let five = || lit("11111", E);
    let step = |b: &str| {
        let (top, below) = (call(h.take, five(), stack()), call(DROP, five(), stack()));
        call(dispatch, top, lit(b, below))
    };
    let pending = || call(h.unpair, V1, E);
    let run = d.define_rec(|n| {
        [append(pending(), call(final_, E, stack())),
         append(pending(), call(n, V0, step("0"))),
         append(pending(), call(n, V0, step("1")))]
    });

    // print: the canonical ASCII text of a program x, starting with nothing
    // pending and Cmd on the stack.
    let start = || lit(&format!("{}{}", code_of(""), Cmd.code()), E);
    let print = |x: Term| call(run, x, start());
    d.define(print(E), print(lit("0", V0)), print(lit("1", V0)));

    d.0.iter().map(|[base, s0, s1]| format!("define {base} {s0} {s1}\n")).collect()
}
