//! Language 0: what a Bloop program is, how it's written in bits, and what
//! its terms mean. To know what a proof proves, this is what has to be read.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- Programs

pub enum Term {
    /// The empty string, `e`.
    E,
    /// A bit, and then the rest.
    Bit(bool, Box<Term>),
    Var(u32),
    /// A call of a function on two arguments.
    Call(u32, Box<Term>, Box<Term>),
}

/// The three forms that a function's first argument can have.
pub enum Case { E, Zero, One }

/// The name of a known equation: a function's, for one of the three cases, or
/// a theorem.
pub enum Eqn { Fn(u32, Case), Thm(u32) }

/// A known equation, or a term, which stands for `t = t`.
pub enum Fact { Eqn(Eqn), Term(Term) }

/// A step to a part of an equation or a term: past a bit, or to the first or
/// second argument of a call.
pub enum Step { S, A, B }

pub enum Command {
    /// The next function: what it gives for `e`, `0.v0` and `1.v0`, where v1
    /// is its second argument.
    Define(Term, Term, Term),
    /// Replace the part of a fact at a path, by an equation, or if there is
    /// none, by its normal form.
    Rewrite(Fact, Seq<Step>, Option<Eqn>),
    /// `Induct(f, p, t, ..)`: conclude `f v0 p = t` from three facts.
    Induct(u32, Term, Term, Fact, Fact, Fact),
    /// Confirm that an equation has these two sides.
    Qed(Eqn, Term, Term),
}

pub type Program = Seq<Command>;

// ---------------------------------------------------------------- Encoding

pub type Bits = Seq<bool>;

/// An index: its binary digits, lowest first, each after a 1, and then a 0.
pub open spec fn index(n: nat) -> Bits
    decreases n,
{
    if n == 0 { seq![false] } else { seq![true, n % 2 == 1] + index(n / 2) }
}

pub open spec fn encode_term(t: Term) -> Bits
    decreases t,
{
    match t {
        Term::E => seq![false, false],
        Term::Bit(b, rest) => seq![false, true, b] + encode_term(*rest),
        Term::Var(n) => seq![true, false] + index(n as nat),
        Term::Call(f, a, b) =>
            seq![true, true] + index(f as nat) + encode_term(*a) + encode_term(*b),
    }
}

pub open spec fn encode_eqn(eqn: Eqn) -> Bits {
    match eqn {
        Eqn::Fn(f, case) => seq![false] + index(f as nat) + match case {
            Case::E => seq![false],
            Case::Zero => seq![true, false],
            Case::One => seq![true, true],
        },
        Eqn::Thm(n) => seq![true] + index(n as nat),
    }
}

pub open spec fn encode_fact(fact: Fact) -> Bits {
    match fact {
        Fact::Term(t) => seq![false] + encode_term(t),
        Fact::Eqn(eqn) => seq![true] + encode_eqn(eqn),
    }
}

pub open spec fn encode_path(path: Seq<Step>) -> Bits
    decreases path.len(),
{
    if path.len() == 0 {
        seq![false, false]
    } else {
        (match path[0] {
            Step::S => seq![false, true],
            Step::A => seq![true, false],
            Step::B => seq![true, true],
        }) + encode_path(path.drop_first())
    }
}

pub open spec fn encode_command(command: Command) -> Bits {
    match command {
        Command::Define(base, step0, step1) =>
            seq![false, false] + encode_term(base) + encode_term(step0) + encode_term(step1),
        Command::Rewrite(fact, path, eqn) =>
            seq![false, true] + encode_fact(fact) + encode_path(path) + match eqn {
                Some(eqn) => seq![false] + encode_eqn(eqn),
                None => seq![true],
            },
        Command::Induct(f, p, t, fact, fact0, fact1) =>
            seq![true, false] + index(f as nat) + encode_term(p) + encode_term(t)
                + encode_fact(fact) + encode_fact(fact0) + encode_fact(fact1),
        Command::Qed(eqn, l, r) =>
            seq![true, true] + encode_eqn(eqn) + encode_term(l) + encode_term(r),
    }
}

pub open spec fn encode(program: Program) -> Bits
    decreases program.len(),
{
    if program.len() == 0 {
        seq![]
    } else {
        encode_command(program[0]) + encode(program.drop_first())
    }
}

/// The bits in some bytes, the lowest of each byte first.
pub open spec fn bits_in(bytes: Seq<u8>) -> Bits {
    Seq::new(8 * bytes.len(), |i: int| (bytes[i / 8] >> ((i % 8) as u8)) & 1 == 1)
}

pub open spec fn zeros(n: nat) -> Bits {
    Seq::new(n, |i: int| false)
}

/// Whether a file with these bytes holds these bits: they come first, then a 1,
/// and then only as many zeros as it takes to fill the last byte.
pub open spec fn holds(bytes: Seq<u8>, bits: Bits) -> bool {
    exists|n: nat| n < 8 && bits_in(bytes) == bits + seq![true] + #[trigger] zeros(n)
}

// ----------------------------------------------------------------- Meaning

/// What a function gives for each case of its first argument.
pub struct Definition {
    pub base: Term,
    pub step0: Term,
    pub step1: Term,
}

/// The functions f0, f1, and so on.
pub type Functions = Seq<Definition>;

/// A string for each variable.
pub type Values = spec_fn(u32) -> Bits;

/// The value of the function f for the strings x and p.
pub open spec fn call(fs: Functions, f: nat, x: Bits, p: Bits) -> Bits
    decreases f, x.len(), 1nat, Term::E,
{
    if f >= fs.len() {
        seq![]
    } else if x.len() == 0 {
        body(fs, f, x, p, fs[f as int].base)
    } else if x[0] {
        body(fs, f, x, p, fs[f as int].step1)
    } else {
        body(fs, f, x, p, fs[f as int].step0)
    }
}

/// The value of a part of f's definition, for the strings x and p. There, v0 is
/// what follows x's first bit, and v1 is p. It may call functions before f, and
/// f itself for v0.
pub open spec fn body(fs: Functions, f: nat, x: Bits, p: Bits, t: Term) -> Bits
    decreases f, x.len(), 0nat, t,
{
    match t {
        Term::E => seq![],
        Term::Bit(b, rest) => seq![b] + body(fs, f, x, p, *rest),
        Term::Var(n) => if n == 1 {
            p
        } else if n == 0 && x.len() > 0 {
            x.drop_first()
        } else {
            seq![]
        },
        Term::Call(g, a, b) =>
            if (g as nat) < f {
                call(fs, g as nat, body(fs, f, x, p, *a), body(fs, f, x, p, *b))
            } else if g as nat == f && x.len() > 0 {
                call(fs, f, x.drop_first(), body(fs, f, x, p, *b))
            } else {
                seq![]
            },
    }
}

/// The value of a term, given those of its variables.
pub open spec fn value(fs: Functions, t: Term, vars: Values) -> Bits
    decreases t,
{
    match t {
        Term::E => seq![],
        Term::Bit(b, rest) => seq![b] + value(fs, *rest, vars),
        Term::Var(n) => vars(n),
        Term::Call(f, a, b) =>
            call(fs, f as nat, value(fs, *a, vars), value(fs, *b, vars)),
    }
}

/// An equation is true if both sides have the same value, whatever their
/// variables are.
pub open spec fn is_true(fs: Functions, l: Term, r: Term) -> bool {
    forall|vars: Values| #[trigger] value(fs, l, vars) == value(fs, r, vars)
}

/// Whether a program states an equation, with a `Qed`.
pub open spec fn states(program: Program, l: Term, r: Term) -> bool {
    exists|i: int| 0 <= i < program.len() && match #[trigger] program[i] {
        Command::Qed(_, a, b) => a == l && b == r,
        _ => false,
    }
}

/// The functions that a program defines, in order.
pub open spec fn functions_of(program: Program) -> Functions
    decreases program.len(),
{
    if program.len() == 0 {
        seq![]
    } else {
        let rest = functions_of(program.drop_first());
        match program[0] {
            Command::Define(base, step0, step1) => seq![Definition { base, step0, step1 }] + rest,
            _ => rest,
        }
    }
}

/// Whether every equation that a program states is true of the functions that it
/// defines.
pub open spec fn all_true(program: Program) -> bool {
    forall|l: Term, r: Term| #[trigger] states(program, l, r)
        ==> is_true(functions_of(program), l, r)
}

} // verus!
