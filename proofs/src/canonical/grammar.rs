//! Binary syntax, specified independently of the printer's actions.
//! A stack holds the nonterminals still to read. Its representation is
//! shared with the printer so the induction can use the same stack.
//! No transition inspects output or calls the printer, scanner, decimal
//! conversion, or ASCII parser.

use bloop::{Command, Term};
use bloop_ascii::functions::{AFTER, APPEND, DROP, EQUAL, TAKE};
use bloop_ascii::symbols::{SYMBOL_BITS, SYMBOLS, Sym, Sym::*, stack_code};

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
/// At the terminator allow zero (no pairs) or a most significant 1.
fn end_index(program: &mut Vec<Command>) -> u32 {
    let nonempty = define(program, [reject(), reject(), Term::call(AFTER, X, E)]);
    define(program, [reject(), X, Term::call(nonempty, X, E)])
}

/// Consume one bit of a production. Q is the stack below its top symbol.
fn production(symbol: Sym, bit: bool, end: u32) -> Term {
    let put = |syms: &[Sym]| push(syms, Q);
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
        (TermF0 | TermR0, false) => Q,
        (TermF0, true) => put(&[BitF]),
        (TermR0, true) => put(&[BitR]),
        (BitF | BitR, _) => put(&[TermR]),
        (TermF1 | TermR1, false) => index(&[]),
        (TermF1 | TermR1, true) => index(&[TermF, TermF]),
        (IdxM, false) => Term::call(end, Q, E),
        (IdxM, true) => put(&[IdxD]),
        (IdxD, b) => push(&[IdxM], Q.after([true, b])),

        (Fact, false) => put(&[TermF]),
        (Fact, true) | (Just, false) => put(&[Eqn]),
        (Eqn, false) => index(&[Case]),
        (Eqn, true) => index(&[]),
        (Case, true) => put(&[Case1]),
        (Case, false) | (Case1, _) | (Just, true) => Q,

        (PathS, false) => put(&[PathS0]),
        (PathS, true) => put(&[PathS1]),
        (Path, false) => put(&[Path0]),
        (Path, true) => put(&[Path1]),
        (Path0, false) => Q,
        (PathS0 | Path0, true) | (PathS1 | Path1, _) => put(&[Path]),
    }
}

/// Compile one column of the production table to a tree over the top code.
fn column(program: &mut Vec<Command>, bit: bool, end: u32, prefix: usize, width: usize) -> u32 {
    let [zero, one] = [0, 1].map(|b| {
        let code = 2 * prefix + b;
        if width == 1 {
            SYMBOLS.get(code).map_or_else(reject, |&sym| production(sym, bit, end))
        } else {
            Term::call(column(program, bit, end, code, width - 1), X, Q)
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
    let [zero, one] = columns.map(|next| {
        let width = Term::literal(vec![true; SYMBOL_BITS]);
        let top = Term::call(TAKE, width.clone(), Q);
        let rest = Term::call(DROP, width, Q);
        Term::call(accept, X, Term::call(next, top, rest))
    });
    // Empty input is allowed. After a complete command only Nl remains.
    let at = |sym| Term::call(EQUAL, Q, push(&[sym], E));
    define(program, [Term::call(APPEND, at(Cmd), at(Nl)), zero, one])
}
