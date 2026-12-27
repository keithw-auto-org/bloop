//! Binary syntax, specified independently of the printer's actions.
//! A stack holds the nonterminals still to read. Its representation is
//! shared with the printer so the induction can use the same stack.
//! No transition inspects output or calls the printer, scanner, decimal
//! conversion, or ASCII parser.

use bloop::{Command, Term};
use bloop_ascii::functions::{AFTER, AND, APPEND, DROP, EQUAL, NOT, UNPAIR};
use bloop_ascii::symbols::{INDEX_BITS, SYMBOL_BITS, SYMBOLS, Sym, Sym::*, stack_code};

const E: Term = Term::e();
const X: Term = Term::var(0);
const Q: Term = Term::var(1);

fn push(symbols: &[Sym], rest: Term) -> Term {
    rest.after(stack_code(symbols).bytes().map(|b| b == b'1'))
}

pub(super) fn start() -> Term {
    push(&[Cmd], E)
}

fn reject() -> Term {
    push(&[Err], E)
}

fn define(program: &mut Vec<Command>, bodies: [Term; 3]) -> u32 {
    let number = program.len() as u32; // This prefix contains only definitions.
    program.push(Command::Define(bodies));
    number
}

/// A partial index records its bits, newest first, as (1 b)* 0.
/// The first pair holds the most significant bit seen so far.
/// At the terminator allow zero (no pairs) or a most significant 1, followed
/// by at most `INDEX_BITS - 1` more pairs.
fn end_index(program: &mut Vec<Command>) -> u32 {
    let most = Term::literal(vec![true; INDEX_BITS - 1]);
    let too_many = Term::call(DROP, most, Term::call(UNPAIR, X, E));
    let below = Term::call(AND, Term::call(NOT, too_many.clone(), E), Term::call(AFTER, X, E));
    let checked = Term::call(APPEND, below, Term::call(AND, too_many, reject()));
    let nonempty = define(program, [reject(), reject(), checked]);
    define(program, [reject(), X, Term::call(nonempty, X, E)])
}

/// Consume one bit of a production. X is the stack below its top symbol.
fn production(symbol: Sym, bit: bool, end: u32) -> Term {
    let put = |syms: &[Sym]| push(syms, X);
    let index = |then: &[Sym]| push(&[IdxM], put(then).after([false]));
    match (symbol, bit) {
        (Err, _) | (PathS0, false) => reject(),
        (Cmd | Nl, false) => put(&[Cmd0]),
        (Cmd | Nl, true) => put(&[Cmd1]),
        (Cmd0, false) => put(&[TermF, TermF, TermF, Nl]),
        (Cmd0, true) => put(&[Fact, PathS, Just, Nl]),
        (Cmd1, false) => index(&[TermF, TermF, Fact, Fact, Fact, Nl]),
        (Cmd1, true) => put(&[Eqn, TermF, TermF, Nl]),

        (TermF, false) => put(&[TermF0]),
        (TermR, false) => put(&[TermR0]),
        (TermF, true) => put(&[TermF1]),
        (TermR, true) => put(&[TermR1]),
        (TermF0 | TermR0, false) => X,
        (TermF0, true) => put(&[BitF]),
        (TermR0, true) => put(&[BitR]),
        (BitF | BitR, _) => put(&[TermR]),
        (TermF1 | TermR1, false) => index(&[]),
        (TermF1 | TermR1, true) => index(&[TermF, TermF]),
        (IdxM, false) => Term::call(end, X, E),
        (IdxM, true) => put(&[IdxD]),
        (IdxD, b) => push(&[IdxM], X.after([true, b])),

        (Fact, false) => put(&[TermF]),
        (Fact, true) | (Just, false) => put(&[Eqn]),
        (Eqn, false) => index(&[Case]),
        (Eqn, true) => index(&[]),
        (Case, true) => put(&[Case1]),
        (Case, false) | (Case1, _) | (Just, true) => X,

        (PathS, false) => put(&[PathS0]),
        (PathS, true) => put(&[PathS1]),
        (Path, false) => put(&[Path0]),
        (Path, true) => put(&[Path1]),
        (Path0, false) => X,
        (PathS0 | Path0, true) | (PathS1 | Path1, _) => put(&[Path]),
    }
}

/// Compile one column of the production table to a tree over the code of the
/// stack's top symbol.
fn column(program: &mut Vec<Command>, bit: bool, end: u32, prefix: usize, width: usize) -> u32 {
    let [zero, one] = [0, 1].map(|b| {
        let code = 2 * prefix + b;
        if width == 1 {
            SYMBOLS.get(code).map_or_else(reject, |&sym| production(sym, bit, end))
        } else {
            Term::call(column(program, bit, end, code, width - 1), X, E)
        }
    });
    define(program, [reject(), zero, one])
}

/// Append the grammar to the fixed prefix. Its last definition accepts
/// exactly a sequence of complete commands when started at Cmd.
pub(super) fn append_to(program: &mut Vec<Command>) -> u32 {
    let end = end_index(program);
    let columns = [false, true].map(|b| column(program, b, end, 0, SYMBOL_BITS));
    let accept = program.len() as u32;
    let [zero, one] = columns.map(|next| Term::call(accept, X, Term::call(next, Q, E)));
    // Empty input is allowed. After a complete command only Nl remains.
    let at = |sym| Term::call(EQUAL, Q, push(&[sym], E));
    define(program, [Term::call(APPEND, at(Cmd), at(Nl)), zero, one])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::statement::definitions;
    use bloop::{Checker, Tail, decode, encode};

    /// Runs the grammar, by having a checker normalize calls of it.
    struct Grammar {
        checker: Checker,
        accept: u32,
    }

    impl Grammar {
        fn new() -> Grammar {
            let (definitions, accept) = definitions();
            let mut checker = Checker::default();
            definitions.iter().for_each(|cmd| checker.run(cmd).unwrap());
            Grammar { checker, accept }
        }

        fn accepts(&mut self, bits: &[bool]) -> bool {
            let call = Term::call(self.accept, Term::literal(bits.to_vec()), start());
            let answer = self.checker.normalize(&call, None).unwrap().unwrap();
            assert_eq!(answer.tail, Tail::E);
            assert!(answer.bits.is_empty() || answer.bits == [true]);
            !answer.bits.is_empty()
        }
    }

    /// Whether the checker's decoder reads these bits.
    fn decodes(bits: &[bool]) -> bool {
        decode(bits).is_ok()
    }

    // The proof says that the printer accepts exactly what this grammar does.
    // It can't say that the grammar is the checker's, which is written in Rust.

    #[test]
    fn every_short_bitstring_is_read_as_the_checker_does() {
        let mut grammar = Grammar::new();
        let mut accepted = 0;
        for len in 0..=14 {
            for word in 0..1u32 << len {
                let bits: Vec<bool> = (0..len).map(|i| word >> i & 1 == 1).collect();
                assert_eq!(grammar.accepts(&bits), decodes(&bits), "{bits:?}");
                accepted += u32::from(decodes(&bits));
            }
        }
        assert!(accepted > 500, "only {accepted} are well-formed");
    }

    #[test]
    fn long_indices_are_read_as_the_checker_does() {
        // `define vN e e`, for numbers N of about 32 bits.
        let mut grammar = Grammar::new();
        for bits in 0..40 {
            let power = [vec![false; bits], vec![true]].concat();
            for numeral in [vec![true; bits], vec![false; bits], power] {
                let index = numeral.iter().flat_map(|&b| [true, b]).chain([false]);
                let start = [false, false, true, false].into_iter();
                let program: Vec<bool> = start.chain(index).chain([false; 4]).collect();
                let ok = numeral.len() <= INDEX_BITS && numeral.last() != Some(&false);
                assert_eq!((grammar.accepts(&program), decodes(&program)), (ok, ok), "{numeral:?}");
            }
        }
    }

    #[test]
    fn damaged_programs_are_read_as_the_checker_does() {
        // One of every command, with every kind of fact, equation, and term.
        let sample = "\
define e 01 1.v205
rewrite f12 0 e BS f3@1
rewrite f4@0 A
rewrite t7 BA t10
induct f1 v1 f0 1.f9 e v1 e t0 f2@e 0
qed t3 e 10
";
        let bits = encode(&bloop_ascii::parse(sample).unwrap());
        let mut grammar = Grammar::new();
        assert!(grammar.accepts(&bits));
        let mut accepted = 0;
        for i in 0..bits.len() {
            // Cut off, or with a bit flipped, dropped, or added.
            let (before, after) = (&bits[..i], &bits[i + 1..]);
            for middle in [&[!bits[i]][..], &[], &[bits[i], false], &[bits[i], true]] {
                let bits = [before, middle, after].concat();
                assert_eq!(grammar.accepts(&bits), decodes(&bits), "at bit {i}, {middle:?}");
                accepted += usize::from(decodes(&bits));
            }
            assert_eq!(grammar.accepts(before), decodes(before), "cut at bit {i}");
        }
        assert!(accepted > 0 && accepted < 4 * bits.len(), "{accepted} are well-formed");
    }
}
