//! Whether what the checker accepts is true.
//!
//! The other tests say which proofs the checker should accept or reject.
//! This one makes random definitions and inductions, and tests every theorem
//! the checker accepts on concrete strings. It needs no evaluator of its
//! own: for a theorem `l = r` and some strings, it asks the checker to
//! normalize `equal l r`, which must be `1`.
//!
//! For a longer run: `SOUNDNESS_CASES=1000000 cargo test --release --test soundness`.

mod common;

use bloop::{Case, Command, Eqn, Fact, Step, Tail, Term, check_bits, encode};
use bloop_ascii::{parse, print};
use common::Rng;

/// Defines `f0` through `f7`, of which `f6` is equality.
const BASIC_DEFINITIONS: &str = include_str!("examples/basic_definitions.txt");
const EQUAL: u32 = 6;

/// The first random function.
const FIRST: u32 = 8;

type Bodies = [Term; 3];

/// What a random term may contain.
#[derive(Clone, Copy)]
struct Scope<'a> {
    vars: &'a [u32],
    /// The variables that a call's first argument may contain.
    firsts: &'a [u32],
    /// Functions below this may be called.
    fns: u32,
    /// The function being defined, if any, which may call itself on `v0`.
    own: Option<u32>,
}

/// A random term with calls nested at most `depth` deep.
///
/// Unrestricted definitions can turn a few bits into astronomically many. So
/// a call's first argument, which sets how often its function recurses, is
/// only bits and a variable: never the result of a call, nor, in a
/// definition, the parameter, which may grow at each step (`Scope::firsts`).
fn term(rng: &mut Rng, depth: u32, scope: Scope) -> Term {
    let bits: Vec<bool> = (0..rng.below(5).saturating_sub(2)).map(|_| rng.below(2) == 1).collect();
    let tail = match rng.below(if depth == 0 { 3 } else { 6 }) {
        1 | 2 if !scope.vars.is_empty() => {
            Term::var(scope.vars[rng.below(scope.vars.len() as u64) as usize])
        }
        0..3 => Term::e(),
        3 if scope.own.is_some() => {
            let parameter = match rng.below(2) {
                0 => Term::var(1),
                _ => term(rng, depth - 1, scope),
            };
            Term::call(scope.own.unwrap(), Term::var(0), parameter)
        }
        _ => {
            let first = term(rng, 0, Scope { vars: scope.firsts, ..scope });
            let f = rng.below(u64::from(scope.fns)) as u32;
            Term::call(f, first, term(rng, depth - 1, scope))
        }
    };
    tail.after(bits)
}

/// Rebuilds `t`, replacing each variable or call for which `new` gives a term.
fn replace(t: &Term, new: &impl Fn(&Tail) -> Option<Term>) -> Term {
    let tail = new(&t.tail).unwrap_or_else(|| match &t.tail {
        Tail::Call(f, a, b) => Term::call(*f, replace(a, new), replace(b, new)),
        tail => Term { bits: Vec::new(), tail: tail.clone() },
    });
    tail.after(t.bits.clone())
}

fn subst(t: &Term, bindings: &[(u32, Term)]) -> Term {
    replace(t, &|tail| match tail {
        Tail::Var(x) => bindings.iter().find(|(y, _)| x == y).map(|(_, u)| u.clone()),
        _ => None,
    })
}

/// The bodies of a function `g` that is `f` with its parameter fixed at `p`,
/// or, if `p` is `v1`, a copy of `f`. Now and then a body is made as if for
/// the other case, giving a near miss that the checker should reject.
fn specialize(rng: &mut Rng, f: u32, bodies: &Bodies, p: &Term, g: u32) -> Bodies {
    fn body(t: &Term, f: u32, p: &Term, copy: bool, g: u32) -> Term {
        replace(t, &|tail| match tail {
            Tail::Var(1) => Some(p.clone()),
            Tail::Call(h, _, q) if *h == f => {
                let parameter = if copy { body(q, f, p, copy, g) } else { Term::var(1) };
                Some(Term::call(g, Term::var(0), parameter))
            }
            _ => None,
        })
    }
    let copy = *p == Term::var(1);
    bodies.each_ref().map(|t| match rng.below(8) {
        0 => body(t, f, &Term::var(1), !copy, g),
        _ => body(t, f, p, copy, g),
    })
}

/// A random attempt at an induction: a program ending in `induct`, and the
/// two sides of the theorem that it proves if the checker accepts it.
fn attempt(rng: &mut Rng) -> (Vec<Command>, Term, Term) {
    let mut defs: Vec<Bodies> = Vec::new();
    for own in FIRST..FIRST + 1 + rng.below(2) as u32 {
        let step = Scope { vars: &[0, 1], firsts: &[0], fns: own, own: Some(own) };
        let base = term(rng, 1, Scope { vars: &[1], firsts: &[], fns: own, own: None });
        defs.push([base, term(rng, 2, step), term(rng, 2, step)]);
    }
    let g = FIRST + defs.len() as u32;
    let f = g - 1;
    // Few random terms follow f's recursion, so usually compare f with a
    // function made to. A definition can only use v0 and v1, so P must too.
    let made = rng.below(4) > 0;
    let vars: &[u32] = if made { &[0, 1] } else { &[0, 1, 2] };
    let p = match rng.below(3) {
        0 => Term::var(1),
        _ => term(rng, 1, Scope { vars, firsts: vars, fns: g, own: None }),
    };
    let t = if made {
        defs.push(specialize(rng, f, &defs[(f - FIRST) as usize], &p, g));
        Term::call(g, Term::var(0), Term::var(1))
    } else {
        term(rng, 2, Scope { vars, firsts: vars, fns: g, own: None })
    };

    let mut program = parse(BASIC_DEFINITIONS).unwrap();
    program.extend(defs.into_iter().map(Command::Define));
    let v0 = || Term::var(0);
    let shapes = [
        (Case::E, Term::e()),
        (Case::Zero, v0().after([false])),
        (Case::One, v0().after([true])),
    ];
    let mut theorem = 0..;
    let facts = shapes.map(|(case, shape)| {
        if made {
            return Fact::Eqn(Eqn::Fn(g, case));
        }
        // Normalizing states what t is in this case.
        let case = subst(&t, &[(0, shape)]);
        program.push(Command::Rewrite(Fact::Term(case), vec![Step::B], None));
        Fact::Eqn(Eqn::Thm(theorem.next().unwrap()))
    });
    program.push(Command::Induct(f, p.clone(), t.clone(), facts));
    (program, Term::call(f, v0(), p), t)
}

/// Whether `left = right` for some random values of its variables, by
/// having the checker normalize `equal left right` for each.
fn holds(rng: &mut Rng, definitions: &[Command], left: &Term, right: &Term) -> bool {
    let mut program = definitions.to_vec();
    for i in 0..8 {
        let mut word = || Term::literal((0..rng.below(4)).map(|_| rng.below(2) == 1).collect());
        let values = [0, 1, 2].map(|x| (x, word()));
        let equal = Term::call(EQUAL, subst(left, &values), subst(right, &values));
        program.push(Command::Rewrite(Fact::Term(equal.clone()), vec![Step::B], None));
        program.push(Command::Qed(Eqn::Thm(i), equal, Term::literal(vec![true])));
    }
    check_bits(&encode(&program)).is_ok()
}

#[test]
fn accepted_inductions_are_true() {
    let cases = std::env::var("SOUNDNESS_CASES").map_or(5000, |n| n.parse().unwrap());
    let mut rng = Rng(0x50d4_b100);
    let mut accepted = 0;
    for _ in 0..cases {
        let (program, left, right) = attempt(&mut rng);
        if check_bits(&encode(&program)).is_err() {
            continue;
        }
        accepted += u32::from(left != right);
        let is_define = |cmd: &&Command| matches!(cmd, Command::Define(_));
        let definitions: Vec<Command> = program.iter().filter(is_define).cloned().collect();
        assert!(
            holds(&mut rng, &definitions, &left, &right),
            "the checker proved something false:\n{}",
            print(&program).unwrap()
        );
    }
    eprintln!("{accepted} of {cases} random inductions accepted");
    // The test means nothing if it hardly ever gets a theorem to try.
    assert!(accepted > cases / 10, "only {accepted} of {cases} were accepted");
}
