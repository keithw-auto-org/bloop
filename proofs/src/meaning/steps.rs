//! The induction: the printer, `MEANING` and the rule for text go through a
//! program together, and stay in step.

use super::filter::{At, between};
use crate::canonical::numerals::{self, Numerals};
use crate::canonical::printer::{ANY, END, define_stack, ends, errors_end_in_nul};
use crate::strings::*;
use bloop::Term;
use bloop_ascii::functions::*;
use bloop_ascii::symbols::{SYMBOL_BITS, SYMBOLS, Sym, Sym::*, stack_code};
use bloop_prove::*;

/// Where in a command the three are.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    /// At its start, or after its first bit, which prints nothing.
    Start,
    /// In one that is left out.
    Drop,
    /// In one that stays.
    Copy,
    /// After `qed`, before what it cites.
    Word,
    /// In what it cites.
    Cited,
    /// After that. The statement has begun, but not its text.
    Statement,
}

use Place::*;

const PLACES: [Place; 6] = [Start, Drop, Copy, Word, Cited, Statement];
const PLACE_BITS: usize = 3;

/// What a `qed` still needs after what it cites.
const SIDES: [Sym; 3] = [TermF, TermF, Nl];

impl Place {
    fn code(self) -> String {
        format!("{:0PLACE_BITS$b}", PLACES.iter().position(|p| *p == self).unwrap())
    }

    /// The mode of `MEANING`.
    fn mode(self) -> &'static str {
        match self {
            Start | Drop => "00",
            Copy | Statement => "10",
            Word | Cited => "11",
        }
    }

    /// The state of the rule for text.
    fn at(self) -> String {
        between(match self {
            Start => At::Start,
            Drop => At::Drop,
            Copy => At::Copy,
            Word => At::Word,
            Cited | Statement => At::Cited,
        })
    }

    /// The printer's stack for the claims, when it's q for the program.
    fn claims_stack(self, q: &Term) -> Term {
        match self {
            Start | Drop => lit(&Cmd.code(), &E),
            Copy | Statement => q.clone(),
            Word | Cited => lit(&stack_code(&SIDES), &E),
        }
    }
}

/// The next place, for a bit b with `sym` on top of the printer's stack.
fn next(place: Place, sym: Sym, b: bool) -> Place {
    match (place, sym) {
        (_, Cmd | Nl) => Start,
        (Start, Cmd0) => if b { Drop } else { Copy },
        (Start, _) => if b { Word } else { Drop },
        (Word, _) => Cited,
        (Cited, TermF) => Statement,
        (Statement, TermF0) => if b { Statement } else { Copy },
        (Statement, _) => Copy,
        _ => place,
    }
}

/// Proves `and n (print (meaning x)) = and n (filter (print x))` from the start,
/// and `and n (nul_free (print (meaning x))) = n`.
pub fn prove(p: &mut Prover, s: Strings, n: &Numerals, filter: u32) -> (Thm, Thm) {
    let run = |x: &Term, q: &Term| call(RUN, x, q);
    let pass = |t: &Term, at: At| call(filter, t, &lit(&between(at), &E));

    // What each place does with a number's digits.
    n.copy_digits(p, |t| pass(t, At::Copy));
    n.read_digits(p, |t, _| pass(t, At::Drop));
    n.read_digits(p, |t, _| pass(t, At::Cited));
    let skip: [&dyn Fn(&Term) -> Term; 2] = [&|t| pass(t, At::Drop), &|t| pass(t, At::Cited)];
    numerals::decimal_goes_through(p, |t| pass(t, At::Copy), &skip);
    errors_end_in_nul(p);
    // After a line, the printer goes on as from the start, but for a line feed.
    let [nl, cmd] = [Nl, Cmd].map(|sym| lit(&sym.code(), &E));
    p.prove_rule(&run(&V0, &nl), &lit("01010000", &run(&V0, &cmd)), &[(0, 1)]);

    // What may be on the stack: any of these, and then the end of the command.
    let list = [TermF, Fact, Eqn, Case, PathS, Just].map(|sym| (sym, ANY));
    let list: Vec<_> = list.into_iter().chain([(Nl, END)]).collect();
    let list = define_stack(p, &[(ANY, &list)]);
    p.prove_rule(&call(list, &V0, &lit(END, &E)), &not(&V0), &[(0, 1)]);
    let list = |q: &Term| call(list, q, &lit(ANY, &E));
    let same = |q: &Term, syms: &[Sym]| call(EQUAL, q, &lit(&stack_code(syms), &E));
    let cited = |q: &Term| app(&same(q, &SIDES), &same(q, &[Case, TermF, TermF, Nl]));

    // v1 is a place, and then the printer's stack. These depend on both.
    let below = |sym: Sym| if matches!(sym, IdxM | IdxD) { one(AFTER, &V0) } else { V0 };
    let mut possible = Vec::new();
    let mut given = [Vec::new(), Vec::new()];
    let mut places = [Vec::new(), Vec::new()];
    for place in PLACES {
        for &sym in SYMBOLS {
            let key = format!("{}{}", place.code(), sym.code());
            let below = below(sym);
            possible.push((key.clone(), match (place, sym) {
                (_, Err) => E,
                (Start, Cmd | Cmd0 | Cmd1) | (Copy | Drop, Nl) => not(&V0),
                (Start, _) | (_, Cmd | Cmd0 | Cmd1 | Nl) => E,
                (Word, Eqn) => same(&V0, &SIDES),
                (Word, _) => E,
                (Cited, Case | Case1) => same(&V0, &SIDES),
                (Cited, IdxM | IdxD) => cited(&below),
                (Cited, TermF) => same(&V0, &SIDES[1..]),
                (Cited, _) => E,
                (Statement, TermF0 | TermF1 | BitF) => same(&V0, &SIDES[1..]),
                (Statement, _) => E,
                (Copy | Drop, _) => list(&below),
            }));
            for b in [false, true] {
                let i = usize::from(b);
                let said = one(SAY, &lit(["0", "1"][i], &lit(&sym.code(), &V0)));
                given[i].push((key.clone(), match (place, sym, b) {
                    (Copy | Statement, _, _) => said,
                    (Start, Cmd0, false) => said,
                    (Start, Cmd1, true) => lit(&text("qed t0"), &E),
                    _ => E,
                }));
                places[i].push((key.clone(), lit(&next(place, sym, b).code(), &E)));
            }
        }
    }
    let possible = p.table(&possible, &E);
    let given = given.map(|rows| p.table(&rows, &E));
    let places = places.map(|rows| p.table(&rows, &E));
    // And these only on the place.
    let by_place = |p: &mut Prover, row: &dyn Fn(Place) -> Term| {
        p.table(&PLACES.map(|place| (place.code(), row(place))), &E)
    };
    let mode = by_place(p, &|place| lit(place.mode(), &V0));
    let at = by_place(p, &|place| lit(&place.at(), &E));
    let claims_stack = by_place(p, &|place| place.claims_stack(&V0));
    let stack = by_place(p, &|_| V0);

    // What is below a symbol may be on top once that is gone.
    let mut may_be_on_top = |place: Place, below: &Term, splits| {
        let there = one(possible, &lit(&place.code(), &V0));
        let t = p.prove(&and(below, &and(&there, &V1)), &and(below, &V1), &[(0, splits)]);
        let t = p.simplify(&t);
        p.rule(t);
    };
    may_be_on_top(Copy, &list(&V0), 7); // and Drop, which allows the same
    may_be_on_top(Cited, &cited(&V0), 22);

    let q = one(stack, &V1);
    let clean = one(NUL_FREE, &run(&V0, &q));
    let when = |t: &Term| and(&one(possible, &V1), &and(&clean, &tagged(t)));
    let l = when(&run(&call(MEANING_FROM, &V0, &one(mode, &V1)), &one(claims_stack, &V1)));
    let r = when(&call(filter, &run(&V0, &q), &one(at, &V1)));
    let base = subst(&r, &[(0, E)]);
    let f = p.define(|f| {
        let go = |b: usize| {
            let bit = ["0", "1"][b];
            let next = app(&one(places[b], &V1), &one(NEXT, &lit(bit, &q)));
            let rest = call(s.then, &call(f, &V0, &next), &one(given[b], &V1));
            and(&one(possible, &V1), &rest)
        };
        [base, go(0), go(1)]
    });
    let depth = (PLACE_BITS + SYMBOL_BITS + 2) as u32;
    let t = p.both(f, &V1, &l, &r, &[(1, depth + 2 * SYMBOL_BITS as u32)]);

    // From the start.
    let start = lit(&format!("{}{}", Start.code(), Cmd.code()), &E);
    let t = p.inst(&t, &[(1, start.clone())]);
    let t = p.simplify(&t);
    let t = p.unprefix(TAIL, &t);
    let same_text = p.simplify(&t);

    // By the same steps, the text of the claims has no NUL if the program's has
    // none.
    let claims = run(&call(MEANING_FROM, &V0, &one(mode, &V1)), &one(claims_stack, &V1));
    let l = and(&one(possible, &V1), &and(&clean, &one(NUL_FREE, &claims)));
    let r = and(&one(possible, &V1), &clean);
    let base = subst(&r, &[(0, E)]);
    let f = p.define(|f| {
        let go = |b: usize| {
            let bit = ["0", "1"][b];
            let next = app(&one(places[b], &V1), &one(NEXT, &lit(bit, &q)));
            and(&one(possible, &V1), &call(f, &V0, &next))
        };
        [base, go(0), go(1)]
    });
    let t = p.both(f, &V1, &l, &r, &[(1, depth + 2 * SYMBOL_BITS as u32)]);
    let t = p.inst(&t, &[(1, start)]);
    let stays_clean = p.simplify(&t);
    (same_text, stays_clean)
}

/// Proves that `MEANING` can be applied one command at a time: `and n (meaning
/// (x y)) = and n (meaning x) (meaning y)`, from the start.
pub fn joining(p: &mut Prover, s: Strings) -> Thm {
    let (ends, ends_clean) = ends(p);
    let start = lit(&format!("00{}", Cmd.code()), &E);
    let from = |x: &Term, state: &Term| call(MEANING_FROM, x, state);
    let stack = |state: &Term| one(TAIL, &one(TAIL, state));
    // Between commands, it goes on as it started. Here its state is v0, and v1
    // is what comes after x.
    let between = |t: &Term| and(&call(ends, &E, &stack(&V0)), &tagged(t));
    let t = p.prove(&between(&from(&V1, &V0)), &between(&from(&V1, &start)), &[(0, 9), (1, 1)]);
    let t = p.simplify(&t);
    p.rule(t);

    // The mode in front of the stack always has two bits.
    for b in ["0", "1"] {
        let state = app(&one(MEANING_MODE, &lit(b, &V0)), &V1);
        let t = p.prove(&stack(&state), &V1, &[(0, 2 + SYMBOL_BITS as u32)]);
        let t = p.simplify(&t);
        p.rule(t);
    }

    // So by induction on x, with what comes after x and the state as a pair.
    let [after, state] = parts(&V1);
    let when = |t: &Term| and(&call(ends, &V0, &stack(&state)), &tagged(t));
    let l = when(&from(&app(&V0, &after), &state));
    let r = when(&app(&from(&V0, &state), &from(&after, &start)));
    let base = subst(&r, &[(0, E)]);
    // What the function gives for a bit, and its next state, are what it does
    // with a program that starts with that bit.
    let f = p.define(|f| {
        let go = |b: &str| {
            let read = lit(b, &state);
            let next = app(&one(MEANING_MODE, &read), &one(NEXT, &lit(b, &stack(&state))));
            let rest = call(f, &V0, &s.pair(&after, &next));
            call(s.then, &rest, &one(MEANING_GIVE, &read))
        };
        [base, go("0"), go("1")]
    });
    let t = p.both(f, &V1, &l, &r, &[]);
    let t = p.inst(&t, &[(1, s.pair(&V1, &start))]);
    let t = p.simplify(&t);
    let t = p.unprefix(TAIL, &t);
    let t = p.simplify(&t);
    let clean = p.inst(&ends_clean, &[(1, lit(&Cmd.code(), &E))]);
    p.rule(clean);
    p.simplify(&t)
}

fn text(s: &str) -> String {
    s.bytes().flat_map(|b| (0..8).map(move |i| if b >> i & 1 == 1 { '1' } else { '0' })).collect()
}
