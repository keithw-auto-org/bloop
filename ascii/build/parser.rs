//! The generator for the Bloop parser of canonical ASCII. `lib/parser.md`
//! explains it, and the `proofs` crate proves that it's right.
//!
//! It has a reader, which is right about text that the printer prints but
//! careless about any other. It reads a bit at a time, and looks only at the
//! bits it needs to tell what comes next. The parser prints what it read, and
//! compares that with its input.

use crate::decimal::{DROP, NONEMPTY, SUCC, TAIL};
use crate::define::*;
use crate::symbols::{INDEX_BITS, Sym, Sym::*, stack_code};
use bloop::Term;

/// What to do on reading some text: the bits to output, and the next state.
/// In both, `v0` is what follows the pattern of the state it is read in.
#[derive(Clone)]
struct Choice {
    text: String,
    out: Term,
    next: Term,
}

/// The rows of a table: some bits, and what a string that starts with them
/// gives, where `v0` is the rest of it.
type Rows = Vec<(String, Term)>;

/// The reader's states: `0`, then the printer's stack, between atoms; and `1`
/// and a number, then some data, elsewhere.
#[derive(Default)]
struct States {
    count: usize,
    out: Rows,
    next: Rows,
}

impl States {
    /// A new state's code.
    fn new_state(&mut self) -> String {
        self.count += 1;
        format!("1{:07b}", self.count - 1)
    }
}

/// `skip`, then n ones and a 0, then a state: ignore n bits first.
fn skipping(skip: &str, n: usize, state: Term) -> Term {
    if n == 0 { state } else { lit(&format!("{skip}{}0", "1".repeat(n)), state) }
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
                .cloned()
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
            self.next.push((row, skipping(skip, then - at - 1, lit(&state, V0))));
            self.add(skip, &state, then, left);
        }
    }
}

/// Defines a function that looks up the start of its argument in some rows,
/// with a function for each prefix that several rows share.
fn define_rows(d: &mut Defs, rows: &[(String, Term)], other: &Term) -> u32 {
    let steps = ['0', '1'].map(|b| {
        let below: Rows = rows
            .iter()
            .filter_map(|(k, t)| k.strip_prefix(b).map(|k| (k.to_string(), t.clone())))
            .collect();
        match &below[..] {
            [] => other.clone(),
            [(k, t)] if k.is_empty() => t.clone(),
            _ => {
                assert!(below.iter().all(|(k, _)| !k.is_empty()), "overlapping rows");
                call(define_rows(d, &below, other), V0, V1)
            }
        }
    });
    let [step0, step1] = steps;
    d.define(other.clone(), step0, step1)
}

/// The functions that the reader uses, by number.
struct Uses {
    unpair: u32,
    after: u32,
    code: u32,
    value: u32,
}

/// The names and codes of the reader's states that the proof mentions.
type Names = Vec<(&'static str, String)>;

/// Adds the reader: `read_from t s` gives the bits for the text t, from the
/// state s.
fn define_reader(d: &mut Defs, f: &Uses) -> (u32, Names) {
    let mut s = States::default();
    let _error = s.new_state();
    let [skip, space, at_sign, line, term, path, number, function] = [(); 8].map(|_| s.new_state());
    let option = |text: &str, out: &str, next: Term| Choice {
        text: ascii(text),
        out: lit(out, E),
        next,
    };
    let between = |names: &[Sym], rest: Term| lit(&format!("0{}", stack_code(names)), rest);
    let in_number = |names: &[Sym]| lit(&format!("{number}0{}", stack_code(names)), V0);
    let in_term = || lit(&term, V0);

    // Skipping: one more bit is gone.
    for b in ["0", "1"] {
        for (n, next) in [("10", V0), ("11", lit(&format!("{skip}1"), V0))] {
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
            next: lit(state, rest),
        })
    };
    let ends = |out: &str| -> Vec<Choice> {
        separators([(); 3].map(|_| lit(out, E)), [V0, V0, V0]).collect()
    };
    s.add(&skip, "0", 0, ends(""));
    let atom = |names: &[Sym]| format!("{space}{}", stack_code(names));
    s.add(&skip, &atom(&[TermF]), 0, vec![
        option("e", "00", between(&[], V0)),
        option("0", "010", in_term()),
        option("1", "011", in_term()),
        option("v", "10", in_number(&[])),
        option("f", "11", in_number(&[TermF, TermF])),
    ]);
    s.add(&skip, &atom(&[Fact]), 0, vec![
        option("e", "000", between(&[], V0)),
        option("0", "0010", in_term()),
        option("1", "0011", in_term()),
        option("v", "010", in_number(&[])),
        option("t", "11", in_number(&[])),
        option("f", "", lit(&format!("{function}0"), V0)),
    ]);
    s.add(&skip, &atom(&[PathS]), 0, vec![
        option("S", "01", lit(&path, V0)),
        option("A", "10", lit(&path, V0)),
        option("B", "11", lit(&path, V0)),
    ]);
    for (name, out) in [(Just, "0"), (Eqn, "")] {
        s.add(&skip, &atom(&[name]), 0, vec![
            option("f", &format!("{out}0"), in_number(&[Case])),
            option("t", &format!("{out}1"), in_number(&[])),
        ]);
    }
    s.add(&skip, &format!("{at_sign}{}", stack_code(&[Case])), 0, vec![
        option("e", "0", between(&[], V0)),
        option("0", "10", between(&[], V0)),
        option("1", "11", between(&[], V0)),
    ]);
    // After a line feed: another command. If the last one was a rewrite
    // without an equation, that has to be said first.
    let nl = format!("{line}{}", stack_code(&[Nl]));
    s.add(&skip, &nl, 0, vec![
        option("define", "00", between(&[TermF, TermF, TermF, Nl], V0)),
        option("rewrite", "01", between(&[Fact, PathS, Just, Nl], V0)),
        option("induct f", "10", in_number(&[TermF, TermF, Fact, Fact, Fact, Nl])),
        option("qed", "11", between(&[Eqn, TermF, TermF, Nl], V0)),
    ]);
    for b in ["0", "1"] {
        let row = |rows: &Rows| {
            rows.iter().find(|(k, _)| *k == format!("{b}{nl}")).unwrap().1.clone()
        };
        let (out, next) = (lit("1", row(&s.out)), row(&s.next));
        let pattern = format!("{b}{line}{}", stack_code(&[Just, Nl]));
        s.out.push((pattern.clone(), out));
        s.next.push((pattern, next));
    }
    let mut options = vec![
        option("0", "010", in_term()),
        option("1", "011", in_term()),
        option(".v", "10", in_number(&[])),
        option(".f", "11", in_number(&[TermF, TermF])),
    ];
    options.extend(ends("00"));
    s.add(&skip, &term, 0, options);
    let mut options = vec![
        option("S", "01", lit(&path, V0)),
        option("A", "10", lit(&path, V0)),
        option("B", "11", lit(&path, V0)),
    ];
    options.extend(ends("00"));
    s.add(&skip, &path, 0, options);
    // In a number, the data is its digit list so far, then the stack.
    let code = |out: &str| {
        let numeral = call(f.value, call(f.unpair, V0, E), lit(&"1".repeat(INDEX_BITS), E));
        lit(out, append(call(f.code, numeral, E), lit("0", E)))
    };
    let below = |names: &[Sym]| lit(&stack_code(names), call(f.after, V0, E));
    for state in [&number, &function] {
        let mut options: Vec<Choice> = (0..10)
            .map(|d| option(&d.to_string(), "", lit(&format!("{state}{}10", "11".repeat(d)), V0)))
            .collect();
        if *state == number {
            options.extend(separators([(); 3].map(|_| code("")), [(); 3].map(|_| below(&[]))));
        } else {
            let outs = [code("011"), E, code("10")];
            options.extend(separators(outs, [below(&[TermF, TermF]), E, below(&[Case])]));
        }
        s.add(&skip, state, 0, options);
    }


    let out = define_rows(d, &s.out, &E);
    let next = define_rows(d, &s.next, &E);
    // At the end, a last rewrite without an equation still has to say so.
    let last = vec![(format!("{line}{}", stack_code(&[Just, Nl])), lit("1", E))];
    let last = define_rows(d, &last, &E);
    let read_from = d.define_rec(|n| {
        let go = |b| {
            append(call(out, lit(b, V1), E), call(n, V0, call(next, lit(b, V1), E)))
        };
        [call(last, V1, E), go("0"), go("1")]
    });
    let states = vec![
        ("READING_TERM", term), ("READING_PATH", path), ("READING_NUMBER", number),
        ("READING_FUNCTION", function), ("READ_LINE", line),
    ];
    (read_from, states)
}

/// Adds the parser's definitions, given the numbers of the printer's, and gives
/// the numbers of those that have names, and the names of the reader's states.
pub fn generate(d: &mut Defs, printer: impl Fn(&str) -> u32) -> (Vec<(&'static str, u32)>, Names) {
    let one = |f: u32, x: Term| call(f, x, E);

    // any1: whether x has a 1.
    let any1 = d.define_rec(|n| [E, one(n, V0), lit("1", E)]);
    // nul_free: whether the text t has no NUL, given the bits read so far of
    // its first byte. It goes on if there aren't seven of them, before this
    // one. Then the rest starts with this bit in the byte, and otherwise with
    // none, and the byte needs a 1.
    let nul_free = d.define_rec(|n| {
        let goes_on = || not(one(NONEMPTY, call(DROP, lit("111111", E), V1)));
        let rest = |b| call(n, V0, and(goes_on(), lit(b, V1)));
        [lit("1", E), and(append(goes_on(), one(any1, V1)), rest("0")), rest("1")]
    });

    // code: the index code of some bits, without the 0 at its end.
    let code = d.define_rec(|n| [E, lit("10", one(n, V0)), lit("11", one(n, V0))]);
    // Numerals: twice x, x's length plus p, and ten times x.
    let double = d.define(E, lit("00", V0), lit("01", V0));
    let plus = d.define_rec(|n| {
        let next = || one(SUCC, call(n, V0, V1));
        [V1, next(), next()]
    });
    let ten = d.define_rec(|n| {
        let twice = || one(double, one(n, V0));
        [E, twice(), call(plus, lit("1111111111", E), twice())]
    });
    // cut: the numeral for the first bits of x, as many as p has. Like all
    // numerals, it has no 0 at its end.
    let cut = d.define_rec(|n| {
        let rest = || call(n, V0, one(TAIL, V1));
        [E, one(double, rest()), and(V1, lit("1", rest()))]
    });
    // value: the numeral for a list of digits, lowest first, each as that many
    // ones and then a 0. But only its first bits, as many as p has. Ten times
    // something ends with a 0 bit, so each digit needs one bit less of the rest,
    // and all but the lowest digits don't matter.
    let value = d.define_rec(|n| {
        let kept = |x| and(V1, call(cut, x, V1));
        [E, kept(one(ten, call(n, V0, one(TAIL, V1)))), kept(one(SUCC, call(n, V0, V1)))]
    });

    let uses = Uses { unpair: printer("UNPAIR"), after: printer("AFTER"), code, value };
    let (read_from, states) = define_reader(d, &uses);
    // read: the program for a text. The start is like the end of a line.
    let line = &states.iter().find(|(name, _)| *name == "READ_LINE").unwrap().1;
    let start = lit(&format!("{line}{}", stack_code(&[Nl])), E);
    let read = d.unary(|t| call(read_from, t, start.clone()));
    // parse: 1 and then the program for a text, if it's canonical, and
    // otherwise e.
    let parse = d.unary(|t| {
        let program = || one(read, t.clone());
        let same = call(printer("EQUAL"), one(printer("PRINT"), program()), t.clone());
        and(and(one(nul_free, t.clone()), same), lit("1", program()))
    });

    let functions = vec![
        ("NUL_FREE", nul_free), ("CODE", code), ("TWICE", double), ("PLUS", plus), ("TEN", ten),
        ("CUT", cut), ("VALUE", value), ("READ_FROM", read_from), ("READ", read), ("PARSE", parse),
    ];
    (functions, states)
}
