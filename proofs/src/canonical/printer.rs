//! Parsing undoes printing: an induction over the program being printed, for
//! every state that the printer can be in.

use super::bounded::index_value;
use super::numerals::Numerals;
use super::parser::{ascii, read_from};
use crate::strings::*;
use bloop::{Tail, Term};
use bloop_ascii::functions::*;
use bloop_ascii::symbols::{SYMBOL_BITS, Sym, Sym::*, stack_code};
use bloop_prove::*;

/// What may come next on the printer's stack: a list of terms and facts, then
/// the rest of a command; or a rewrite's last two parts; or its last; or
/// nothing. `DEAD` is for a stack that the printer never has. These are states
/// of a machine that reads the stack; `define_stack` numbers the others.
pub(crate) const ANY: &str = "00000";
const JUST: &str = "00001";
const NL: &str = "00010";
pub(crate) const END: &str = "00011";
const DEAD: &str = "00100";

/// What the printer's stack may be.
struct Printer {
    /// `stack q s` is whether the printer can have the stack q, where s is
    /// one of the constants above.
    stack: u32,
    /// Whether q can be the stack after a number; after a function's number,
    /// for a call in a fact; and after one in an equation in a fact.
    after_number: u32,
    after_call: u32,
    after_function: u32,
}

/// The first `n` bits dropped.
fn drop(n: usize, t: &Term) -> Term {
    call(DROP, &Term::literal(vec![true; n]), t)
}

/// The stack q without its first `n` symbols.
fn pop(n: usize, q: &Term) -> Term {
    drop(n * SYMBOL_BITS, q)
}

/// What the printer prints on reading b with the stack q, and its next stack.
fn step(b: &str, q: &Term) -> [Term; 2] {
    [one(SAY, &lit(b, q)), one(NEXT, &lit(b, q))]
}

impl Printer {
    fn new(p: &mut Prover) -> Printer {
        errors_end_in_nul(p);
        let list = [(TermF, ANY), (Fact, ANY), (PathS, JUST), (Nl, END)];
        let stack = define_stack(p, &[(ANY, &list), (JUST, &[(Just, NL)]), (NL, &[(Nl, END)])]);
        let list = call(stack, &V0, &lit(ANY, &E));
        let after_call = p.table(&[(stack_code(&[TermF, TermF]), list.clone())], &E);
        let after_function = p.table(&[(stack_code(&[Case]), list.clone())], &E);
        let mut rows = vec![(stack_code(&[Case]), list)];
        for name in [TermF, Fact, PathS, Nl] {
            let below = call(stack, &lit(&name.code(), &V0), &lit(ANY, &E));
            rows.push((name.code(), p.simp(&below).r.as_ref().clone()));
        }
        let after_number = p.table(&rows, &E);
        Printer { stack, after_number, after_call, after_function }
    }

    fn stack(&self, state: &str, q: &Term) -> Term {
        call(self.stack, q, &lit(state, &E))
    }
}

/// Adds the rule that an error state ignores the rest and ends with NUL.
pub(crate) fn errors_end_in_nul(p: &mut Prover) {
    let dead = p.define(|f| [E, one(f, &V0), one(f, &V0)]);
    let text = one(NUL_FREE, &call(RUN, &V0, &lit(&Err.code(), &E)));
    p.both_rule(dead, &V1, &text, &E, &[]);
}

/// Defines whether a stack is what is allowed from a state, as a machine that
/// reads the stack a bit at a time. `moves` says which symbols may come next in
/// a state, and the state after each. A stack has to stop in `END`.
pub(crate) fn define_stack(p: &mut Prover, moves: &[(&str, &[(Sym, &str)])]) -> u32 {
    let mut states = 5; // The constants above are the first five.
    let mut rows: Vec<(String, Term)> = Vec::new();
    for &(from, symbols) in moves {
        // The states within a symbol, and the bits of it that lead to each.
        let mut within = vec![(from.to_string(), String::new())];
        while let Some((state, read)) = within.pop() {
            for b in ["0", "1"] {
                let read = format!("{read}{b}");
                let next = match symbols.iter().find(|(s, _)| s.code().starts_with(&read)) {
                    None => DEAD.to_string(),
                    Some((s, then)) if s.code() == read => then.to_string(),
                    Some(_) => {
                        states += 1;
                        let new = format!("{:0width$b}", states - 1, width = ANY.len());
                        within.push((new.clone(), read));
                        new
                    }
                };
                rows.push((format!("{b}{state}"), lit(&next, &E)));
            }
        }
    }
    for state in [END, DEAD] {
        rows.extend(["0", "1"].map(|b| (format!("{b}{state}"), lit(DEAD, &E))));
    }
    assert!(states <= 1 << ANY.len(), "the states need longer codes");
    let next = p.table(&rows, &E);
    let ended = p.table(&[(END.to_string(), yes())], &E);
    let stack = p.define(|f| {
        let go = |b| call(f, &V0, &one(next, &lit(b, &V1)));
        [one(ended, &V1), go("0"), go("1")]
    });
    let f = p.define(|f| [E, one(f, &V0), one(f, &V0)]);
    p.both_rule(f, &V1, &call(stack, &V0, &lit(DEAD, &E)), &E, &[]);
    stack
}

/// The printer sometimes finishes something without printing anything, and
/// the parser finds out only at the separator that comes next.
struct CatchUp {
    /// Whether text begins with one of the separators that can come next.
    begins: u32,
    /// The condition on the printer's stack, which is v1.
    stack: Term,
    /// The parser's state, which `out` and the stack v1 bring up to date.
    state: Term,
    out: Term,
    /// The digits read, if this is the end of a number, are v2.
    /// How many symbols of the stack it takes to see this.
    symbols: usize,
}

impl CatchUp {
    fn prove(&self, p: &mut Prover) -> Thm {
        let begins = self.begins;
        let printed = call(RUN, &V0, &V1);
        let good = one(NUL_FREE, &printed);
        // What is printed next begins with a separator, or has a NUL.
        let l = and(&self.stack, &good);
        let r = and(&self.stack, &and(&good, &one(begins, &printed)));
        let bits = |symbols| (symbols * SYMBOL_BITS) as u32;
        let on_stack = bits(self.symbols.max(1));
        let begun = p.prove(&l, &r, &[(1, on_stack), (0, 5), (1, 1)]);

        // Any text t that begins with one will do, under any condition n.
        let (n, t) = (V3, V4);
        let when = |u: &Term| and(&self.stack, &and(&n, &and(&one(begins, &t), &tagged(u))));
        let l = when(&read_from(&t, &self.state));
        let r = when(&app(&self.out, &read_from(&t, &lit("0", &V1))));
        let any_text = p.prove(&l, &r, &[(1, bits(self.symbols))]);
        let t = p.inst(&any_text, &[(3, good.clone()), (4, printed.clone())]);
        let caught_up = p.simplify(&t);

        // Put the two together.
        let l = tagged(&read_from(&printed, &self.state));
        let r = tagged(&app(&self.out, &read_from(&printed, &lit("0", &V1))));
        let [l, r] = [l, r].map(|side| {
            let t = p.within(&and(&HOLE, &side), &begun);
            p.simplify(&t)
        });
        let r = p.sym(&r);
        let t = p.trans(&l, &caught_up);
        p.trans(&t, &r)
    }
}

/// A function that says whether text begins with one of some characters.
fn begins_with(p: &mut Prover, characters: &str) -> u32 {
    let row = |c: char| (ascii(&c.to_string()), yes());
    p.table(&characters.chars().map(row).collect::<Vec<_>>(), &E)
}

/// Proves the rules for catching up in every state where that can happen.
fn catch_up(p: &mut Prover, s: Strings, printer: &Printer) {
    let mut begins = |separators| begins_with(p, separators);
    let (space, line, at) = (begins(" "), begins("\n"), begins("@"));
    let (space_or_line, any) = (begins(" \n"), begins(" \n@"));

    // First, what the parser does at a separator, whatever the stack v0 is.
    let mut at_separator = |begins: u32, state: Term, out: Term, stack: Term| {
        let begins = one(begins, &V1);
        let l = and(&begins, &tagged(&read_from(&V1, &state)));
        let now = read_from(&V1, &lit("0", &stack));
        let r = and(&begins, &tagged(&app(&out, &now)));
        p.prove_rule(&l, &r, &[(1, 12)]);
    };
    let index = |digits: &Term| s.pair(&index_value(digits), &E);
    let [digits, below] = parts(&V0);
    let number = index(&digits);
    let nl = lit(&stack_code(&[Nl]), &V0);
    let just = |rest: &Term| lit(&format!("0{}", stack_code(&[Just])), rest);
    let two_terms = lit(&stack_code(&[TermF, TermF]), &below);
    let case = lit(&stack_code(&[Case]), &below);
    at_separator(space_or_line, lit(READING_TERM, &V0), lit("00", &E), V0);
    at_separator(space_or_line, lit(READING_PATH, &V0), lit("00", &E), V0);
    at_separator(line, just(&nl), yes(), nl);
    at_separator(any, lit(READING_NUMBER, &V0), number.clone(), below);
    at_separator(space, lit(READING_FUNCTION, &V0), lit("011", &number), two_terms);
    at_separator(at, lit(READING_FUNCTION, &V0), lit("10", &number), case);

    // Then, for the printer's text and a stack that it can have.
    let within = |state: &str, stack: &Term| lit(state, &s.pair(&V2, stack));
    let number = index(&V2);
    let simple = [
        (space_or_line, printer.stack(ANY, &V1), lit(READING_TERM, &V1), lit("00", &E), 0),
        (space_or_line, printer.stack(JUST, &V1), lit(READING_PATH, &V1), lit("00", &E), 2),
        (line, printer.stack(NL, &V1), just(&V1), yes(), 1),
    ];
    let after = |f: u32| one(f, &V1);
    let numbers = [
        (any, after(printer.after_number), within(READING_NUMBER, &V1), number.clone(), 0),
        (
            space,
            after(printer.after_call),
            within(READING_FUNCTION, &pop(2, &V1)),
            lit("011", &number),
            2,
        ),
        (
            at,
            after(printer.after_function),
            within(READING_FUNCTION, &pop(1, &V1)),
            lit("10", &number),
            1,
        ),
    ];
    let count = simple.len();
    let all = simple.into_iter().chain(numbers).enumerate();
    for (i, (begins, stack, state, out, symbols)) in all {
        let case = CatchUp { begins, stack, state, out, symbols };
        let t = case.prove(p);
        if i >= count {
            // The number 0 is printed as a digit outright.
            let zero = p.inst(&t, &[(2, lit("0", &E))]);
            let zero = p.simplify(&zero);
            p.rule(zero);
        }
        p.rule(t);
    }
}

/// Notes on where the printer is, which the proof keeps in front of its stack.
/// The first six are for between atoms: they say what may be on the stack,
/// which is all that matters until its top symbol does. The rest are for
/// within an atom: whether its term or equation began as a fact, or as a
/// rewrite's equation.
mod note {
    pub const LIST: &str = "0000";
    pub const JUST: &str = "0001";
    pub const NL: &str = "0010";
    pub const NUMBER: &str = "0011";
    pub const CALL: &str = "0100";
    pub const CASE: &str = "0101";
    pub const WITHIN: &str = "1000";
    pub const FACT_TERM: &str = "1001";
    pub const FACT_EQN: &str = "1010";
    pub const LAST_EQN: &str = "1011";
}
/// The number of bits in a note.
const NOTE_BITS: usize = LIST.len();

use note::{CALL, CASE, FACT_EQN, FACT_TERM, LAST_EQN, LIST, NUMBER, WITHIN};

/// How the parser follows the printer, by the printer's note and top symbols.
/// In every term, v0 is the rest of the printer's stack.
#[derive(Default)]
struct Follow {
    /// What the printer has read that the parser has not output yet, the
    /// parser's state, and whether the printer's stack is possible.
    states: Vec<(String, [Term; 3])>,
    /// For each bit that the printer reads, what the parser outputs, and the
    /// next note.
    moves: Vec<(String, [Term; 2], [&'static str; 2])>,
}

impl Follow {
    fn new(s: Strings, printer: &Printer) -> Follow {
        let mut f = Follow::default();
        let listed = printer.stack(ANY, &V0);
        let in_rewrite = printer.stack(JUST, &V0);
        let last = printer.stack(NL, &V0);

        // Between atoms.
        for (note, ok) in [
            (LIST, listed.clone()),
            (note::JUST, in_rewrite.clone()),
            (note::NL, last.clone()),
            (NUMBER, one(printer.after_number, &V0)),
            (CALL, one(printer.after_call, &V0)),
            (CASE, one(printer.after_function, &V0)),
        ] {
            f.states.push((note.into(), [E, lit("0", &V0), ok]));
        }
        for (notes, sym, out, next) in [
            (&[LIST, NUMBER, CALL][..], TermF, ["", ""], [WITHIN; 2]),
            (&[LIST, NUMBER], Fact, ["", ""], [FACT_TERM, FACT_EQN]),
            (&[LIST, NUMBER], PathS, ["", ""], [WITHIN; 2]),
            (&[LIST, NUMBER, note::NL], Nl, ["", ""], [WITHIN; 2]),
            (&[NUMBER, CASE], Case, ["0", ""], [LIST, WITHIN]),
            (&[note::JUST], Just, ["", "1"], [LAST_EQN, note::NL]),
        ] {
            for note in notes {
                f.moves.push((format!("{note}{}", sym.code()), out.map(|o| lit(o, &E)), next));
            }
        }

        // Within one.
        let between = |sym: Sym| lit(&format!("0{}", sym.code()), &V0);
        let line = lit(&format!("{}{}", READ_LINE, stack_code(&[Nl])), &V0);
        let ended = printer.stack(END, &V0);
        let (line, ended) = (&line, &ended);
        f.row(WITHIN, Cmd, "", line, ended, ["", ""], [WITHIN; 2]);
        f.row(WITHIN, Cmd0, "0", line, ended, ["00", "01"], [LIST; 2]);
        f.row(WITHIN, Cmd1, "1", line, ended, ["10", "11"], [WITHIN; 2]);
        let (at, ok) = (&between(TermF), &listed);
        f.row(WITHIN, TermF0, "0", at, ok, ["00", ""], [LIST, WITHIN]);
        f.row(WITHIN, TermF1, "1", at, ok, ["10", "11"], [WITHIN; 2]);
        f.row(WITHIN, BitF, "01", at, ok, ["010", "011"], [WITHIN; 2]);
        let at = &between(Fact);
        f.row(FACT_TERM, TermF, "0", at, ok, ["", ""], [FACT_TERM; 2]);
        f.row(FACT_TERM, TermF0, "00", at, ok, ["000", ""], [LIST, FACT_TERM]);
        f.row(FACT_TERM, TermF1, "01", at, ok, ["010", ""], [WITHIN, FACT_TERM]);
        f.row(FACT_TERM, BitF, "001", at, ok, ["0010", "0011"], [WITHIN; 2]);
        f.row(FACT_EQN, Eqn, "1", at, ok, ["", "11"], [FACT_EQN, WITHIN]);
        let at = &lit(READING_TERM, &V0);
        f.row(WITHIN, TermR, "", at, ok, ["", ""], [WITHIN; 2]);
        f.row(WITHIN, TermR0, "0", at, ok, ["00", ""], [LIST, WITHIN]);
        f.row(WITHIN, TermR1, "1", at, ok, ["10", "11"], [WITHIN; 2]);
        f.row(WITHIN, BitR, "01", at, ok, ["010", "011"], [WITHIN; 2]);
        f.row(WITHIN, Eqn, "", &between(Eqn), ok, ["0", "1"], [WITHIN; 2]);
        f.row(LAST_EQN, Eqn, "0", &between(Just), &last, ["00", "01"], [WITHIN; 2]);
        f.row(WITHIN, Case1, "1", &between(Case), ok, ["10", "11"], [LIST; 2]);
        let (at, ok) = (&between(PathS), &in_rewrite);
        f.row(WITHIN, PathS0, "0", at, ok, ["", "01"], [WITHIN; 2]);
        f.row(WITHIN, PathS1, "1", at, ok, ["10", "11"], [WITHIN; 2]);
        let at = &lit(READING_PATH, &V0);
        f.row(WITHIN, Path, "", at, ok, ["", ""], [WITHIN; 2]);
        f.row(WITHIN, Path0, "0", at, ok, ["00", "01"], [note::JUST, WITHIN]);
        f.row(WITHIN, Path1, "1", at, ok, ["10", "11"], [WITHIN; 2]);

        // Within a number, where v0 is the code for the bits read, then the
        // rest of the stack.
        let numeral = call(REVAPP, &one(UNPAIR, &V0), &E);
        let below = one(AFTER, &V0);
        for (note, tag, state, rest, ok, done) in [
            (WITHIN, "", READING_NUMBER, below.clone(), printer.after_number, NUMBER),
            (FACT_TERM, "011", READING_FUNCTION, pop(2, &below), printer.after_call, CALL),
            (FACT_EQN, "10", READING_FUNCTION, pop(1, &below), printer.after_function, CASE),
        ] {
            let at = lit(&format!("{state}0"), &rest);
            let ok = one(ok, &below);
            let read = lit(tag, &one(CODE, &numeral));
            let [m, d] = [IdxM, IdxD].map(|sym| format!("{note}{}", sym.code()));
            f.states.push((m.clone(), [read.clone(), at.clone(), ok.clone()]));
            f.states.push((d.clone(), [app(&read, &yes()), at, ok]));
            f.moves.push((m, [lit(tag, &s.pair(&numeral, &E)), E], [done, note]));
            f.moves.push((d, [E, E], [note; 2]));
        }
        f
    }

    #[allow(clippy::too_many_arguments)]
    fn row(
        &mut self,
        note: &str,
        sym: Sym,
        read: &str,
        parser: &Term,
        ok: &Term,
        out: [&str; 2],
        next: [&'static str; 2],
    ) {
        let key = format!("{note}{}", sym.code());
        self.states.push((key.clone(), [lit(read, &E), parser.clone(), ok.clone()]));
        self.moves.push((key, out.map(|o| lit(o, &E)), next));
    }

    /// Tables of what is read but not output, the parser's state, and whether
    /// the stack is possible.
    fn define_states(&self, p: &mut Prover) -> [u32; 3] {
        [0, 1, 2].map(|i| {
            let row = |(key, terms): &(String, [Term; 3])| (key.clone(), terms[i].clone());
            p.table(&self.states.iter().map(row).collect::<Vec<_>>(), &E)
        })
    }

    /// Tables of what the parser outputs, and of the next note, for each bit.
    fn define_moves(&self, p: &mut Prover) -> [[u32; 2]; 2] {
        let out = [0, 1].map(|b| {
            let rows = self.moves.iter().map(|(key, out, _)| (key.clone(), out[b].clone()));
            p.table(&rows.collect::<Vec<_>>(), &E)
        });
        let next = [0, 1].map(|b| {
            let rows = self.moves.iter().map(|(key, _, next)| (key.clone(), lit(next[b], &E)));
            p.table(&rows.collect::<Vec<_>>(), &E)
        });
        [out, next]
    }
}

/// Proves that parsing undoes printing: `and n (parse t start) = and n x`,
/// where t is the printer's text for x, and n is whether it has no NUL.
///
/// Also adds a rule that rewrites `print x` to the term for t that this is
/// about, and returns the theorem, `start`,
/// and the immediate-output printer for the domain proof.
pub fn parsing_undoes_printing(
    p: &mut Prover,
    s: Strings,
    n: &Numerals, short: [Thm; 2],
) -> (Thm, Term) {
    n.read_digits(p, |t, data| read_from(t, &lit(READING_NUMBER, data)));
    n.read_digits(p, |t, data| read_from(t, &lit(READING_FUNCTION, data)));
    let printer = Printer::new(p);
    catch_up(p, s, &printer);
    short.into_iter().for_each(|t| p.rule(t));
    let follow = Follow::new(s, &printer);
    let [read, state, possible] = follow.define_states(p);
    let [out, next] = follow.define_moves(p);

    // For a program x and a possible state v1: parsing what the printer
    // prints gives what it has read but the parser hasn't output, then x.
    let stack = drop(NOTE_BITS, &V1);
    let text = call(RUN, &V0, &stack);
    let when = |u: &Term| and(&one(possible, &V1), &and(&one(NUL_FREE, &text), &tagged(u)));
    let parsed = when(&read_from(&text, &one(state, &V1)));
    let program = when(&app(&one(read, &V1), &V0));
    // Both sides follow this recursion on x.
    let f = p.define(|f| {
        let go = |b: usize| {
            let [_, below] = step(["0", "1"][b], &stack);
            let rest = call(f, &V0, &app(&one(next[b], &V1), &below));
            and(&one(possible, &V1), &call(s.then, &rest, &one(out[b], &V1)))
        };
        [subst(&program, &[(0, E)]), go(0), go(1)]
    });
    // It takes the note, two symbols, and the start of a number's code to tell
    // the states apart.
    let splits = (NOTE_BITS + 2 * SYMBOL_BITS + 2) as u32;
    let every_state = p.both(f, &V1, &parsed, &program, &[(1, splits)]);

    let start = lit(&format!("{WITHIN}{}", stack_code(&[Cmd])), &E);
    let t = p.inst(&every_state, &[(1, start)]);
    let undone = p.within(&one(TAIL, &HOLE), &t);
    let undone = p.simplify(&undone);
    let text = call(RUN, &V0, &lit(&stack_code(&[Cmd]), &E));
    p.prove_rule(&one(PRINT, &V0), &text, &[(0, 1)]);
    let initial = lit(&format!("{}{}", READ_LINE, stack_code(&[Nl])), &E);
    (undone, initial)
}

/// For any stack q, the grammar accepts x from q iff the printer's
/// remaining output from q contains no NUL. The induction parameter
/// changes to the next stack on each recursive call.
pub(super) fn domain(p: &mut Prover, accept: u32) -> Thm {
    let clean = |stack: &Term| one(NUL_FREE, &call(RUN, &V0, stack));

    // Inspect a stack symbol and, at an index terminator, the most
    // recent pair. The digit lemma discharges the unbounded decimal
    // output. Both the remaining input and stack suffix stay symbolic.
    let depth = (SYMBOL_BITS + 2) as u32;
    let all = p.induct(accept, &V1, &clean(&V1), &[(1, depth)]);
    let initial = p.inst(&all, &[(1, super::grammar::start())]);
    let [l, r] = super::statement::domain_statement(accept);
    let printed = p.simp(&r);
    let back = p.sym(&printed);
    assert_eq!(*initial.l, l);
    p.trans(&initial, &back)
}

/// Defines `ends x q`: with the stack q, the printer is between commands after
/// x. Also proves that this is the same as printing no NUL, by cases on the
/// printer's symbols.
pub(crate) fn ends(p: &mut Prover) -> (u32, Thm) {
    let at = |sym: Sym| call(EQUAL, &V1, &lit(&sym.code(), &E));
    let ends = p.define(|f| {
        let go = |b| call(f, &V0, &step(b, &V1)[1]);
        [app(&at(Cmd), &at(Nl)), go("0"), go("1")]
    });
    let clean = one(NUL_FREE, &call(RUN, &V0, &V1));
    let ends_clean = p.induct(ends, &V1, &clean, &[(1, (SYMBOL_BITS + 2) as u32)]);
    (ends, ends_clean)
}

/// Proves that if a program's text has no NUL, and neither does that of what comes
/// after it, then neither does that of both: `and n (nul_free (print (x y))) = and
/// n (nul_free (print y))`, where n is whether `print x` has no NUL.
pub(super) fn clean_together(p: &mut Prover, s: Strings) -> Thm {
    let (ends, ends_clean) = ends(p);
    let start = lit(&Cmd.code(), &E);
    let depth = (SYMBOL_BITS + 2) as u32;
    let clean = |t: &Term| one(NUL_FREE, t);
    // What is printed for one bit never has a NUL. Only the end may.
    for b in ["0", "1"] {
        let said = clean(&app(&step(b, &V0)[0], &V1));
        let t = p.prove(&said, &clean(&V1), &[(0, depth)]);
        let t = p.simplify(&t);
        p.rule(t);
    }
    // Between commands, it goes on as from the start, but for a line feed.
    let between = p.simp(&call(ends, &E, &V0)).r;
    let l = and(&between, &clean(&call(RUN, &V1, &V0)));
    let r = and(&between, &clean(&call(RUN, &V1, &start)));
    p.prove_rule(&l, &r, &[(0, depth), (1, 1)]);

    // By induction on x, with the stack and what comes after x as a pair.
    let [stack, after] = parts(&V1);
    let when = |t: &Term| and(&call(ends, &V0, &stack), t);
    let l = when(&clean(&call(RUN, &app(&V0, &after), &stack)));
    let r = when(&clean(&call(RUN, &after, &start)));
    let base = subst(&r, &[(0, E)]);
    let f = p.define(|f| {
        let go = |b| call(f, &V0, &s.pair(&step(b, &stack)[1], &after));
        [base, go("0"), go("1")]
    });
    let t = p.both(f, &V1, &l, &r, &[]);
    let t = p.inst(&t, &[(1, s.pair(&start, &V1))]);
    let t = p.simplify(&t);
    let ended = p.inst(&ends_clean, &[(1, start)]);
    p.rule(ended);
    let t = p.simplify(&t);
    // Say that with the printer itself.
    let text = |x: &Term| clean(&one(PRINT, x));
    let [l, r] = [&app(&V0, &V1), &V1].map(|x| p.simp(&and(&text(&V0), &text(x))));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    p.trans(&t, &r)
}

/// Proves that a program's text, if it has no NUL, is followed by the text of
/// whatever comes after the program: `and n (print (x y)) = and n (print x)
/// (print y)`, where n is whether `print x` has no NUL.
pub(super) fn joining(p: &mut Prover, s: Strings) -> Thm {
    let (ends, ends_clean) = ends(p);
    let start = lit(&Cmd.code(), &E);
    let depth = (SYMBOL_BITS + 2) as u32;

    // Between commands, it goes on as it started, but for a line feed. Here
    // the stack is v0, and v1 is what comes after x.
    let between = p.simp(&call(ends, &E, &V0)).r;
    let rest = call(RUN, &V1, &start);
    let l = and(&between, &tagged(&call(RUN, &V1, &V0)));
    let r = and(&between, &tagged(&app(&call(FINAL, &E, &V0), &rest)));
    p.prove_rule(&l, &r, &[(0, depth), (1, 1)]);

    // So by induction on x, with the stack and what comes after x as a pair.
    let [stack, after] = parts(&V1);
    let when = |t: &Term| and(&call(ends, &V0, &stack), &tagged(t));
    let l = when(&call(RUN, &app(&V0, &after), &stack));
    let r = when(&app(&call(RUN, &V0, &stack), &call(RUN, &after, &start)));
    let base = subst(&r, &[(0, E)]);
    let f = p.define(|f| {
        let go = |b| {
            let [now, next] = step(b, &stack);
            call(s.then, &call(f, &V0, &s.pair(&next, &after)), &now)
        };
        [base, go("0"), go("1")]
    });
    let t = p.both(f, &V1, &l, &r, &[]);

    // From the start, and with the printer itself.
    let t = p.inst(&t, &[(1, s.pair(&start, &V1))]);
    let t = p.within(&one(TAIL, &HOLE), &t);
    let t = p.simplify(&t);
    let clean = p.inst(&ends_clean, &[(1, start)]);
    let sides = [&t.l, &t.r].map(|side| match &side.tail {
        Tail::Call(_, _, text) => {
            let t = p.within(&and(&HOLE, text), &clean);
            p.simplify(&t)
        }
        _ => panic!("not an implication: {}", show(side)),
    });
    let back = p.sym(&sides[0]);
    let t = p.trans(&back, &t);
    let t = p.trans(&t, &sides[1]);
    let [l, r] = super::statement::joining_statement().map(|side| p.simp(&side));
    let t = p.trans(&l, &t);
    let r = p.sym(&r);
    p.trans(&t, &r)
}
