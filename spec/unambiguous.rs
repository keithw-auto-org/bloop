//! No two programs have the same bits.
//!
//! Each part's bits show where they end. So if two parts, each followed by
//! something, give the same bits, both the parts and what follows are the same.

use crate::language::*;
use vstd::prelude::*;

verus! {

/// The first n bits of `a + x`, for a of length n, and what follows them.
pub proof fn split(a: Bits, x: Bits)
    ensures
        (a + x).take(a.len() as int) == a,
        (a + x).skip(a.len() as int) == x,
{
    assert((a + x).take(a.len() as int) =~= a);
    assert((a + x).skip(a.len() as int) =~= x);
}

/// Bits of the same length at the start can be taken off.
pub proof fn same_start(a: Bits, x: Bits, b: Bits, y: Bits)
    requires a + x == b + y, a.len() == b.len(),
    ensures a == b, x == y,
{
    split(a, x);
    split(b, y);
}

pub proof fn index_unique(m: nat, n: nat, x: Bits, y: Bits)
    requires index(m) + x == index(n) + y,
    ensures m == n, x == y,
    decreases m,
{
    assert((index(m) + x)[0] == index(m)[0]);
    assert((index(n) + y)[0] == index(n)[0]);
    if m == 0 || n == 0 {
        same_start(index(m), x, index(n), y);
    } else {
        let (a, b) = (seq![true, m % 2 == 1], seq![true, n % 2 == 1]);
        assert(index(m) + x =~= a + (index(m / 2) + x));
        assert(index(n) + y =~= b + (index(n / 2) + y));
        same_start(a, index(m / 2) + x, b, index(n / 2) + y);
        assert(a[1] == b[1]);
        index_unique(m / 2, n / 2, x, y);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn term_unique(s: Term, t: Term, x: Bits, y: Bits)
    requires encode_term(s) + x == encode_term(t) + y,
    ensures s == t, x == y,
    decreases s,
{
    let (p, q) = (encode_term(s) + x, encode_term(t) + y);
    // The first two bits tell which form it is.
    assert(p[0] == encode_term(s)[0] && p[1] == encode_term(s)[1]);
    assert(q[0] == encode_term(t)[0] && q[1] == encode_term(t)[1]);
    match (s, t) {
        (Term::E, Term::E) => same_start(encode_term(s), x, encode_term(t), y),
        (Term::Bit(b, u), Term::Bit(c, v)) => {
            let (a, d) = (seq![false, true, b], seq![false, true, c]);
            assert(p =~= a + (encode_term(*u) + x));
            assert(q =~= d + (encode_term(*v) + y));
            same_start(a, encode_term(*u) + x, d, encode_term(*v) + y);
            assert(a[2] == d[2]);
            term_unique(*u, *v, x, y);
        }
        (Term::Var(m), Term::Var(n)) => {
            let a = seq![true, false];
            assert(p =~= a + (index(m as nat) + x));
            assert(q =~= a + (index(n as nat) + y));
            same_start(a, index(m as nat) + x, a, index(n as nat) + y);
            index_unique(m as nat, n as nat, x, y);
        }
        (Term::Call(f, a1, a2), Term::Call(g, b1, b2)) => {
            let a = seq![true, true];
            let (x2, y2) = (encode_term(*a2) + x, encode_term(*b2) + y);
            let (x1, y1) = (encode_term(*a1) + x2, encode_term(*b1) + y2);
            assert(p =~= a + (index(f as nat) + x1));
            assert(q =~= a + (index(g as nat) + y1));
            same_start(a, index(f as nat) + x1, a, index(g as nat) + y1);
            index_unique(f as nat, g as nat, x1, y1);
            term_unique(*a1, *b1, x2, y2);
            term_unique(*a2, *b2, x, y);
        }
        _ => assert(false),
    }
}

pub open spec fn encode_case(case: Case) -> Bits {
    match case {
        Case::E => seq![false],
        Case::Zero => seq![true, false],
        Case::One => seq![true, true],
    }
}

pub proof fn case_unique(c: Case, d: Case, x: Bits, y: Bits)
    requires encode_case(c) + x == encode_case(d) + y,
    ensures c == d, x == y,
{
    let (p, q) = (encode_case(c) + x, encode_case(d) + y);
    assert(p[0] == encode_case(c)[0] && q[0] == encode_case(d)[0]);
    if !(c is E) && !(d is E) {
        assert(p[1] == encode_case(c)[1] && q[1] == encode_case(d)[1]);
    }
    same_start(encode_case(c), x, encode_case(d), y);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn eqn_unique(e: Eqn, d: Eqn, x: Bits, y: Bits)
    requires encode_eqn(e) + x == encode_eqn(d) + y,
    ensures e == d, x == y,
{
    let (p, q) = (encode_eqn(e) + x, encode_eqn(d) + y);
    assert(p[0] == encode_eqn(e)[0] && q[0] == encode_eqn(d)[0]);
    match (e, d) {
        (Eqn::Fn(f, c), Eqn::Fn(g, k)) => {
            let a = seq![false];
            let (x1, y1) = (encode_case(c) + x, encode_case(k) + y);
            assert(p =~= a + (index(f as nat) + x1));
            assert(q =~= a + (index(g as nat) + y1));
            same_start(a, index(f as nat) + x1, a, index(g as nat) + y1);
            index_unique(f as nat, g as nat, x1, y1);
            case_unique(c, k, x, y);
        }
        (Eqn::Thm(m), Eqn::Thm(n)) => {
            let a = seq![true];
            assert(p =~= a + (index(m as nat) + x));
            assert(q =~= a + (index(n as nat) + y));
            same_start(a, index(m as nat) + x, a, index(n as nat) + y);
            index_unique(m as nat, n as nat, x, y);
        }
        _ => assert(false),
    }
}

pub proof fn fact_unique(e: Fact, d: Fact, x: Bits, y: Bits)
    requires encode_fact(e) + x == encode_fact(d) + y,
    ensures e == d, x == y,
{
    let (p, q) = (encode_fact(e) + x, encode_fact(d) + y);
    assert(p[0] == encode_fact(e)[0] && q[0] == encode_fact(d)[0]);
    match (e, d) {
        (Fact::Term(s), Fact::Term(t)) => {
            let a = seq![false];
            assert(p =~= a + (encode_term(s) + x));
            assert(q =~= a + (encode_term(t) + y));
            same_start(a, encode_term(s) + x, a, encode_term(t) + y);
            term_unique(s, t, x, y);
        }
        (Fact::Eqn(s), Fact::Eqn(t)) => {
            let a = seq![true];
            assert(p =~= a + (encode_eqn(s) + x));
            assert(q =~= a + (encode_eqn(t) + y));
            same_start(a, encode_eqn(s) + x, a, encode_eqn(t) + y);
            eqn_unique(s, t, x, y);
        }
        _ => assert(false),
    }
}

pub open spec fn encode_step(step: Step) -> Bits {
    match step {
        Step::S => seq![false, true],
        Step::A => seq![true, false],
        Step::B => seq![true, true],
    }
}

pub proof fn path_unique(r: Seq<Step>, s: Seq<Step>, x: Bits, y: Bits)
    requires encode_path(r) + x == encode_path(s) + y,
    ensures r == s, x == y,
    decreases r.len(),
{
    let (p, q) = (encode_path(r) + x, encode_path(s) + y);
    assert(p[0] == encode_path(r)[0] && p[1] == encode_path(r)[1]);
    assert(q[0] == encode_path(s)[0] && q[1] == encode_path(s)[1]);
    if r.len() == 0 || s.len() == 0 {
        same_start(encode_path(r), x, encode_path(s), y);
        assert(r =~= s);
    } else {
        let (a, b) = (encode_step(r[0]), encode_step(s[0]));
        let (r1, s1) = (r.drop_first(), s.drop_first());
        assert(p =~= a + (encode_path(r1) + x));
        assert(q =~= b + (encode_path(s1) + y));
        same_start(a, encode_path(r1) + x, b, encode_path(s1) + y);
        assert(a[0] == b[0] && a[1] == b[1]);
        path_unique(r1, s1, x, y);
        assert(r =~= seq![r[0]] + r1);
        assert(s =~= seq![s[0]] + s1);
    }
}

pub open spec fn encode_how(eqn: Option<Eqn>) -> Bits {
    match eqn {
        Some(eqn) => seq![false] + encode_eqn(eqn),
        None => seq![true],
    }
}

pub proof fn how_unique(e: Option<Eqn>, d: Option<Eqn>, x: Bits, y: Bits)
    requires encode_how(e) + x == encode_how(d) + y,
    ensures e == d, x == y,
{
    let (p, q) = (encode_how(e) + x, encode_how(d) + y);
    assert(p[0] == encode_how(e)[0] && q[0] == encode_how(d)[0]);
    match (e, d) {
        (Some(s), Some(t)) => {
            let a = seq![false];
            assert(p =~= a + (encode_eqn(s) + x));
            assert(q =~= a + (encode_eqn(t) + y));
            same_start(a, encode_eqn(s) + x, a, encode_eqn(t) + y);
            eqn_unique(s, t, x, y);
        }
        (None, None) => same_start(encode_how(e), x, encode_how(d), y),
        _ => assert(false),
    }
}

/// Joining parts from the left is the same as joining them from the right.
pub proof fn regroup4(a: Bits, b: Bits, c: Bits, d: Bits, x: Bits)
    ensures a + b + c + d + x == a + (b + (c + (d + x))),
{
    assert(a + b + c + d + x =~= a + b + c + (d + x));
    assert(a + b + c + (d + x) =~= a + b + (c + (d + x)));
    assert(a + b + (c + (d + x)) =~= a + (b + (c + (d + x))));
}

/// The same for seven parts.
pub proof fn regroup7(a: Bits, b: Bits, c: Bits, d: Bits, e: Bits, f: Bits, g: Bits, x: Bits)
    ensures a + b + c + d + e + f + g + x == a + (b + (c + (d + (e + (f + (g + x)))))),
{
    assert(a + b + c + d + e + f + g + x =~= a + b + c + d + e + f + (g + x));
    assert(a + b + c + d + e + f + (g + x) =~= a + b + c + d + e + (f + (g + x)));
    assert(a + b + c + d + e + (f + (g + x)) =~= a + b + c + d + (e + (f + (g + x))));
    assert(a + b + c + d + (e + (f + (g + x))) =~= a + b + c + (d + (e + (f + (g + x)))));
    assert(a + b + c + (d + (e + (f + (g + x)))) =~= a + b + (c + (d + (e + (f + (g + x))))));
    assert(a + b + (c + (d + (e + (f + (g + x))))) =~= a + (b + (c + (d + (e + (f + (g + x)))))));
}

pub proof fn define_unique(
    a1: Term, a2: Term, a3: Term,
    b1: Term, b2: Term, b3: Term,
    x: Bits, y: Bits,
)
    requires encode_command(Command::Define(a1, a2, a3)) + x
        == encode_command(Command::Define(b1, b2, b3)) + y,
    ensures a1 == b1, a2 == b2, a3 == b3, x == y,
{
    let p = encode_command(Command::Define(a1, a2, a3)) + x;
    let q = encode_command(Command::Define(b1, b2, b3)) + y;
    let a = seq![false, false];
    let (x3, y3) = (encode_term(a3) + x, encode_term(b3) + y);
    let (x2, y2) = (encode_term(a2) + x3, encode_term(b2) + y3);
    let (x1, y1) = (encode_term(a1) + x2, encode_term(b1) + y2);
    regroup4(a, encode_term(a1), encode_term(a2), encode_term(a3), x);
    regroup4(a, encode_term(b1), encode_term(b2), encode_term(b3), y);
    same_start(a, x1, a, y1);
    term_unique(a1, b1, x2, y2);
    term_unique(a2, b2, x3, y3);
    term_unique(a3, b3, x, y);
}

pub proof fn rewrite_unique(
    a1: Fact, a2: Seq<Step>, a3: Option<Eqn>,
    b1: Fact, b2: Seq<Step>, b3: Option<Eqn>,
    x: Bits, y: Bits,
)
    requires encode_command(Command::Rewrite(a1, a2, a3)) + x
        == encode_command(Command::Rewrite(b1, b2, b3)) + y,
    ensures a1 == b1, a2 == b2, a3 == b3, x == y,
{
    let p = encode_command(Command::Rewrite(a1, a2, a3)) + x;
    let q = encode_command(Command::Rewrite(b1, b2, b3)) + y;
    let a = seq![false, true];
    let (x3, y3) = (encode_how(a3) + x, encode_how(b3) + y);
    let (x2, y2) = (encode_path(a2) + x3, encode_path(b2) + y3);
    let (x1, y1) = (encode_fact(a1) + x2, encode_fact(b1) + y2);
    regroup4(a, encode_fact(a1), encode_path(a2), encode_how(a3), x);
    regroup4(a, encode_fact(b1), encode_path(b2), encode_how(b3), y);
    same_start(a, x1, a, y1);
    fact_unique(a1, b1, x2, y2);
    path_unique(a2, b2, x3, y3);
    how_unique(a3, b3, x, y);
}

pub proof fn induct_unique(
    f: u32, a1: Term, a2: Term, a3: Fact, a4: Fact, a5: Fact,
    g: u32, b1: Term, b2: Term, b3: Fact, b4: Fact, b5: Fact,
    x: Bits, y: Bits,
)
    requires encode_command(Command::Induct(f, a1, a2, a3, a4, a5)) + x
        == encode_command(Command::Induct(g, b1, b2, b3, b4, b5)) + y,
    ensures f == g, a1 == b1, a2 == b2, a3 == b3, a4 == b4, a5 == b5, x == y,
{
    let p = encode_command(Command::Induct(f, a1, a2, a3, a4, a5)) + x;
    let q = encode_command(Command::Induct(g, b1, b2, b3, b4, b5)) + y;
    let a = seq![true, false];
    let (x5, y5) = (encode_fact(a5) + x, encode_fact(b5) + y);
    let (x4, y4) = (encode_fact(a4) + x5, encode_fact(b4) + y5);
    let (x3, y3) = (encode_fact(a3) + x4, encode_fact(b3) + y4);
    let (x2, y2) = (encode_term(a2) + x3, encode_term(b2) + y3);
    let (x1, y1) = (encode_term(a1) + x2, encode_term(b1) + y2);
    regroup7(a, index(f as nat), encode_term(a1), encode_term(a2), encode_fact(a3),
        encode_fact(a4), encode_fact(a5), x);
    regroup7(a, index(g as nat), encode_term(b1), encode_term(b2), encode_fact(b3),
        encode_fact(b4), encode_fact(b5), y);
    same_start(a, index(f as nat) + x1, a, index(g as nat) + y1);
    index_unique(f as nat, g as nat, x1, y1);
    term_unique(a1, b1, x2, y2);
    term_unique(a2, b2, x3, y3);
    fact_unique(a3, b3, x4, y4);
    fact_unique(a4, b4, x5, y5);
    fact_unique(a5, b5, x, y);
}

pub proof fn qed_unique(
    a1: Eqn, a2: Term, a3: Term,
    b1: Eqn, b2: Term, b3: Term,
    x: Bits, y: Bits,
)
    requires encode_command(Command::Qed(a1, a2, a3)) + x
        == encode_command(Command::Qed(b1, b2, b3)) + y,
    ensures a1 == b1, a2 == b2, a3 == b3, x == y,
{
    let p = encode_command(Command::Qed(a1, a2, a3)) + x;
    let q = encode_command(Command::Qed(b1, b2, b3)) + y;
    let a = seq![true, true];
    let (x3, y3) = (encode_term(a3) + x, encode_term(b3) + y);
    let (x2, y2) = (encode_term(a2) + x3, encode_term(b2) + y3);
    let (x1, y1) = (encode_eqn(a1) + x2, encode_eqn(b1) + y2);
    regroup4(a, encode_eqn(a1), encode_term(a2), encode_term(a3), x);
    regroup4(a, encode_eqn(b1), encode_term(b2), encode_term(b3), y);
    same_start(a, x1, a, y1);
    eqn_unique(a1, b1, x2, y2);
    term_unique(a2, b2, x3, y3);
    term_unique(a3, b3, x, y);
}

pub proof fn command_unique(c: Command, d: Command, x: Bits, y: Bits)
    requires encode_command(c) + x == encode_command(d) + y,
    ensures c == d, x == y,
{
    let (p, q) = (encode_command(c) + x, encode_command(d) + y);
    // The first two bits tell which command it is.
    assert(p[0] == encode_command(c)[0] && p[1] == encode_command(c)[1]);
    assert(q[0] == encode_command(d)[0] && q[1] == encode_command(d)[1]);
    match (c, d) {
        (Command::Define(a1, a2, a3), Command::Define(b1, b2, b3)) => {
            define_unique(a1, a2, a3, b1, b2, b3, x, y);
        }
        (Command::Rewrite(a1, a2, a3), Command::Rewrite(b1, b2, b3)) => {
            rewrite_unique(a1, a2, a3, b1, b2, b3, x, y);
        }
        (Command::Induct(f, a1, a2, a3, a4, a5), Command::Induct(g, b1, b2, b3, b4, b5)) => {
            induct_unique(f, a1, a2, a3, a4, a5, g, b1, b2, b3, b4, b5, x, y);
        }
        (Command::Qed(a1, a2, a3), Command::Qed(b1, b2, b3)) => {
            qed_unique(a1, a2, a3, b1, b2, b3, x, y);
        }
        _ => assert(false),
    }
}

/// No two programs have the same bits.
pub proof fn unambiguous(p: Program, q: Program)
    requires encode(p) == encode(q),
    ensures p == q,
    decreases p.len(),
{
    if p.len() > 0 && q.len() > 0 {
        command_unique(p[0], q[0], encode(p.drop_first()), encode(q.drop_first()));
        unambiguous(p.drop_first(), q.drop_first());
        assert(p =~= seq![p[0]] + p.drop_first());
        assert(q =~= seq![q[0]] + q.drop_first());
    } else {
        // Every command has at least two bits, so neither has any.
        if p.len() > 0 { assert(encode(p).len() >= 2); }
        if q.len() > 0 { assert(encode(q).len() >= 2); }
        assert(p =~= q);
    }
}

/// A file holds only one string of bits: what comes before its last 1.
pub proof fn holds_one(bytes: Seq<u8>, x: Bits, y: Bits)
    requires holds(bytes, x), holds(bytes, y),
    ensures x == y,
    decreases x.len(),
{
    let all = bits_in(bytes);
    let m = choose|m: nat| m < 8 && all == x + seq![true] + #[trigger] zeros(m);
    let n = choose|n: nat| n < 8 && all == y + seq![true] + #[trigger] zeros(n);
    assert(all[x.len() as int] && all[y.len() as int]);
    if x.len() < y.len() {
        assert((x + seq![true] + zeros(m))[y.len() as int] == zeros(m)[y.len() - x.len() - 1]);
    } else if y.len() < x.len() {
        holds_one(bytes, y, x);
    }
    assert(x =~= all.take(x.len() as int) && y =~= all.take(y.len() as int));
}

/// So it holds only one program.
pub proof fn holds_one_program(bytes: Seq<u8>, p: Program, q: Program)
    requires holds(bytes, encode(p)), holds(bytes, encode(q)),
    ensures p == q,
{
    holds_one(bytes, encode(p), encode(q));
    unambiguous(p, q);
}

} // verus!
