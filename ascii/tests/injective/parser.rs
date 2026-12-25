//! The parser that the proof uses as a left inverse of the printer. It reads
//! text a bit at a time and looks only at the bits it needs to tell what
//! comes next, so it is right about printed text and says nothing about any other.

use crate::prover::{E, Prover, V0, V1, call, lit, one};
use crate::strings::app;
use crate::{AFTER, PAIRS, UNPAIR};
use bloop::Term;

/// Text as bits, each byte's least significant first.
pub fn ascii(s: &str) -> String {
    s.bytes().flat_map(|b| (0..8).map(move |i| if b >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// The printer's stack symbols, whose 5-bit codes are their positions.
const SYMBOLS: [&str; 26] = [
    "Err", "Cmd", "Cmd0", "Cmd1", "Nl", "TermF", "TermF0", "TermF1", "TermR", "TermR0", "TermR1",
    "BitF", "BitR", "IdxM", "IdxD", "Fact", "Eqn", "Case", "Case1", "PathS", "PathS0", "PathS1",
    "Path", "Path0", "Path1", "Just",
];

/// The codes of some stack symbols, in order.
pub fn syms(names: &str) -> String {
    let code = |name| format!("{:05b}", SYMBOLS.iter().position(|s| *s == name).unwrap());
    names.split_whitespace().map(code).collect()
}

/// What to do on reading some text: the bits to output, and the next state.
/// In both, `v0` is what follows the pattern of the state it is read in.
struct Choice {
    text: String,
    out: Term,
    next: Term,
}

/// The parser's states: `0`, then the printer's stack, between atoms; and `1`
/// and a number, then some data, elsewhere.
#[derive(Default)]
pub struct States {
    count: usize,
    out: Vec<(String, Term)>,
    next: Vec<(String, Term)>,
}

impl States {
    /// A new state's code.
    pub fn new_state(&mut self) -> String {
        self.count += 1;
        format!("1{:07b}", self.count - 1)
    }
}

/// `skip`, then n ones and a 0, then a state: ignore n bits first.
fn skipping(skip: &str, n: usize, state: Term) -> Term {
    if n == 0 { state } else { lit(&format!("{skip}{}0", "1".repeat(n)), &state) }
}

impl States {
    /// Says what to do in the states that match `pattern` for each text that
    /// may come next, of which `at` bits have been read.
    fn add(&mut self, skip: &str, pattern: &str, at: usize, options: Vec<Choice>) {
        for b in ['0', '1'] {
            let bit = |o: &Choice| o.text.as_bytes()[at] == b as u8;
            let differ = options.iter().any(bit) && !options.iter().all(bit);
            let left: Vec<Choice> = options
                .iter()
                .filter(|o| !differ || bit(o))
                .map(|o| Choice { text: o.text.clone(), out: o.out.clone(), next: o.next.clone() })
                .collect();
            let row = format!("{b}{pattern}");
            if let [o] = &left[..] {
                self.out.push((row.clone(), o.out.clone()));
                self.next.push((row, skipping(skip, o.text.len() - at - 1, o.next.clone())));
                continue;
            }
            // Go on to the next bit where the texts differ.
            let differs = |i: &usize| {
                left.iter().any(|o| o.text.as_bytes()[*i] != left[0].text.as_bytes()[*i])
            };
            let then = (at + 1..).find(differs).unwrap();
            let state = self.new_state();
            self.out.push((row.clone(), E));
            self.next.push((row, skipping(skip, then - at - 1, lit(&state, &V0))));
            self.add(skip, &state, then, left);
        }
    }
}

/// The functions of the parser, and the codes of the states the proof mentions.
pub struct Parser {
    pub parse: u32,
    /// After the first bits of a term, in a path, in a number, and in the
    /// number of a function that may start a fact or an equation.
    pub term: String,
    pub path: String,
    pub number: String,
    pub function: String,
    /// After a line feed.
    pub line: String,
}

impl Parser {
    /// `parse t s`: the bits for the text t, from the state s.
    pub fn parse(&self, t: &Term, s: &Term) -> Term {
        call(self.parse, t, s)
    }

    /// Defines the parser. `value` gives the numeral for a digit list.
    pub fn new(p: &mut Prover, value: u32) -> Parser {
        define(p, value)
    }
}

fn define(p: &mut Prover, value: u32) -> Parser {
    let mut s = States::default();
    let _error = s.new_state();
    let [skip, space, at_sign, line, term, path, number, function] = [(); 8].map(|_| s.new_state());
    let option = |text: &str, out: &str, next: Term| Choice {
        text: ascii(text),
        out: lit(out, &E),
        next,
    };
    let between = |names: &str, rest: &Term| lit(&format!("0{}", syms(names)), rest);
    let in_number = |names: &str| lit(&format!("{number}0{}", syms(names)), &V0);
    let in_term = || lit(&term, &V0);

    // Skipping: one more bit is gone.
    for b in ["0", "1"] {
        for (n, next) in [("10", V0), ("11", lit(&format!("{skip}1"), &V0))] {
            s.out.push((format!("{b}{skip}{n}"), E));
            s.next.push((format!("{b}{skip}{n}"), next));
        }
    }
    // Between atoms: the separator first, then what the stack expects.
    let separators = |out: [Term; 3], rest: [Term; 3]| {
        let [a, b, c] = rest;
        let texts = [(" ", &space, a), ("\n", &line, b), ("@", &at_sign, c)];
        texts.into_iter().zip(out).map(|((text, state, rest), out)| Choice {
            text: ascii(text),
            out,
            next: lit(state, &rest),
        })
    };
    let ends = |out: &str| -> Vec<Choice> {
        separators([(); 3].map(|_| lit(out, &E)), [V0, V0, V0]).collect()
    };
    s.add(&skip, "0", 0, ends(""));
    let atom = |names: &str| format!("{space}{}", syms(names));
    s.add(&skip, &atom("TermF"), 0, vec![
        option("e", "00", between("", &V0)),
        option("0", "010", in_term()),
        option("1", "011", in_term()),
        option("v", "10", in_number("")),
        option("f", "11", in_number("TermF TermF")),
    ]);
    s.add(&skip, &atom("Fact"), 0, vec![
        option("e", "000", between("", &V0)),
        option("0", "0010", in_term()),
        option("1", "0011", in_term()),
        option("v", "010", in_number("")),
        option("t", "11", in_number("")),
        option("f", "", lit(&format!("{function}0"), &V0)),
    ]);
    s.add(&skip, &atom("PathS"), 0, vec![
        option("S", "01", lit(&path, &V0)),
        option("A", "10", lit(&path, &V0)),
        option("B", "11", lit(&path, &V0)),
    ]);
    for (names, out) in [("Just", "0"), ("Eqn", "")] {
        s.add(&skip, &atom(names), 0, vec![
            option("f", &format!("{out}0"), in_number("Case")),
            option("t", &format!("{out}1"), in_number("")),
        ]);
    }
    s.add(&skip, &format!("{at_sign}{}", syms("Case")), 0, vec![
        option("e", "0", between("", &V0)),
        option("0", "10", between("", &V0)),
        option("1", "11", between("", &V0)),
    ]);
    // After a line feed: another command. If the last one was a rewrite
    // without an equation, that has to be said first.
    let nl = format!("{line}{}", syms("Nl"));
    s.add(&skip, &nl, 0, vec![
        option("define", "00", between("TermF TermF TermF Nl", &V0)),
        option("rewrite", "01", between("Fact PathS Just Nl", &V0)),
        option("induct f", "10", in_number("TermF TermF Fact Fact Fact Nl")),
        option("qed", "11", between("Eqn TermF TermF Nl", &V0)),
    ]);
    for b in ["0", "1"] {
        let row = |rows: &[(String, Term)]| {
            rows.iter().find(|(k, _)| *k == format!("{b}{nl}")).unwrap().1.clone()
        };
        let (out, next) = (lit("1", &row(&s.out)), row(&s.next));
        let pattern = format!("{b}{line}{}", syms("Just Nl"));
        s.out.push((pattern.clone(), out));
        s.next.push((pattern, next));
    }
    let mut options = vec![
        option("0", "010", in_term()),
        option("1", "011", in_term()),
        option(".v", "10", in_number("")),
        option(".f", "11", in_number("TermF TermF")),
    ];
    options.extend(ends("00"));
    s.add(&skip, &term, 0, options);
    let mut options = vec![
        option("S", "01", lit(&path, &V0)),
        option("A", "10", lit(&path, &V0)),
        option("B", "11", lit(&path, &V0)),
    ];
    options.extend(ends("00"));
    s.add(&skip, &path, 0, options);
    // In a number, the data is its digit list so far, then the stack.
    let code = |out: &str| lit(out, &one(PAIRS, &one(value, &one(UNPAIR, &V0))));
    let below = |names: &str| lit(&syms(names), &one(AFTER, &V0));
    for state in [&number, &function] {
        let mut options: Vec<Choice> = (0..10)
            .map(|d| option(&d.to_string(), "", lit(&format!("{state}{}10", "11".repeat(d)), &V0)))
            .collect();
        if *state == number {
            options.extend(separators([(); 3].map(|_| code("")), [(); 3].map(|_| below(""))));
        } else {
            let outs = [code("011"), E, code("10")];
            options.extend(separators(outs, [below("TermF TermF"), E, below("Case")]));
        }
        s.add(&skip, state, 0, options);
    }

    let out = p.table(&s.out, &E);
    let next = p.table(&s.next, &E);
    // At the end, a last rewrite without an equation still has to say so.
    let last = p.table(&[(format!("{line}{}", syms("Just Nl")), lit("1", &E))], &E);
    let step = |b: &str, f: u32| {
        let read = lit(b, &V1);
        app(&one(out, &read), &call(f, &V0, &one(next, &read)))
    };
    let parse = p.define(|f| [one(last, &V1), step("0", f), step("1", f)]);
    Parser { parse, term, path, number, function, line }
}
