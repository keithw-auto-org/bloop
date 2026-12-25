//! Unit tests of the checker's term operations and of `encode`. Tests that
//! check whole programs, written in canonical ASCII, are in the `ascii` crate.

mod encode;

use crate::eval::{Memo, normalize};
use crate::hash::{Index, Table};
use crate::store::{Id, Node, Store, Subst};
use crate::{Case, Command, Eqn, Fact, Step, Term, check_bits, decode, encode as to_program};

/// Bits, then `rest`.
fn bits(bits: &str, rest: Term) -> Term {
    rest.after(bits.bytes().map(|b| b == b'1'))
}

fn e() -> Term {
    Term::e()
}

fn var(x: u32) -> Term {
    Term::var(x)
}

fn call(f: u32, a: Term, b: Term) -> Term {
    Term::call(f, a, b)
}

/// Bits written as text, ignoring spaces.
fn to_bits(s: &str) -> Vec<bool> {
    s.bytes().filter(|b| !b.is_ascii_whitespace()).map(|b| b == b'1').collect()
}

#[test]
fn append_encoding_is_35_bits() {
    // `define v1 0.f0 v0 v1 1.f0 v0 v1`, as spelled out in the doc.
    let doc = to_bits("00  10 110  01 0 11 0 10 0 10 110  01 1 11 0 10 0 10 110");
    assert_eq!(doc.len(), 35);
    let step = |b| bits(b, call(0, var(0), var(1)));
    assert_eq!(decode(&doc).unwrap(), vec![Command::Define([var(1), step("0"), step("1")])]);
}

#[test]
fn identical_terms_have_equal_indices() {
    let mut s = Store::default();
    let t = || call(3, bits("01", var(2)), bits("0110", e()));
    assert_eq!(s.add(&t()), s.add(&t()));
    assert_ne!(s.add(&t()), s.add(&call(3, bits("01", var(2)), bits("011", e()))));
    // Built up one bit at a time, or all at once.
    let v2 = s.var(2);
    let one = s.bit(true, v2);
    assert_eq!(s.bit(false, one), s.add(&bits("01", var(2))));
}

#[test]
fn terms_survive_the_store() {
    let mut s = Store::default();
    let long = "01101".repeat(40);
    let nested = call(1, bits("0", var(2)), bits(&long, e()));
    let literals = call(7, bits(&long, e()), bits("1", e()));
    for t in [e(), var(3), bits(&long, e()), bits(&long, nested), bits("10", literals)] {
        let id = s.add(&t);
        assert_eq!(s.term(id), t);
    }
}

#[test]
fn paths() {
    use Step::{A, B, S};
    let mut s = Store::default();
    let v3 = || var(3);
    let f0 = || call(0, var(3), var(4));
    for (t, path, part, replaced) in [
        (bits("01", v3()), vec![S], bits("1", v3()), bits("0", var(9))),
        (bits("01", v3()), vec![S, S], v3(), bits("01", var(9))),
        (bits("0110", e()), vec![S, S], bits("10", e()), bits("01", var(9))),
        (bits("0", f0()), vec![S], f0(), bits("0", var(9))),
        (bits("0", f0()), vec![S, A], v3(), bits("0", call(0, var(9), var(4)))),
        (bits("0", f0()), vec![S, B], var(4), bits("0", call(0, var(3), var(9)))),
        (bits("0", e()), vec![S], e(), bits("0", var(9))),
        (f0(), vec![], f0(), var(9)),
    ] {
        let (t, part, new, replaced) = (s.add(&t), s.add(&part), s.var(9), s.add(&replaced));
        let (found, context) = s.focus(t, &path).unwrap();
        assert_eq!(found, part, "{path:?}");
        assert_eq!(context.fill(&mut s, new), replaced, "{path:?}");
    }
    let literal = s.add(&bits("0110", e()));
    assert!(s.focus(literal, &[A]).is_none());
    assert!(s.focus(literal, &[S, B]).is_none());
}

#[test]
fn suffix_runs_stop_exactly_at_the_selected_bit_or_call() {
    let mut s = Store::default();
    let prefix: Vec<_> = (0..131).map(|i| i % 7 < 3).collect();
    let t = s.add(&call(3, e(), var(2)).after(prefix.clone()));
    let replacement = bits(&"01".repeat(33), var(4));
    let new = s.add(&replacement);
    let mut path = Vec::new();
    for i in 0..=prefix.len() {
        let (part, context) = s.focus(t, &path).unwrap();
        assert_eq!(s.term(part), call(3, e(), var(2)).after(prefix[i..].iter().copied()));
        let result = context.fill(&mut s, new);
        assert_eq!(s.term(result), replacement.clone().after(prefix[..i].iter().copied()));
        path.push(Step::S);
    }
    assert!(s.focus(t, &path).is_none());
    *path.last_mut().unwrap() = Step::B;
    let (part, context) = s.focus(t, &path).unwrap();
    assert_eq!(s.term(part), var(2));
    let result = context.fill(&mut s, new);
    assert_eq!(s.term(result), call(3, e(), replacement).after(prefix));
}

/// Checks that substituting `bindings` in `t` gives `expected`.
fn substitutes(t: Term, bindings: &[(u32, Term)], expected: Term) {
    let mut s = Store::default();
    let bindings: Subst = bindings.iter().map(|(x, u)| (*x, s.add(u))).collect();
    let (t, expected) = (s.add(&t), s.add(&expected));
    assert_eq!(s.subst(t, &bindings), expected);
}

#[test]
fn substitution_is_simultaneous() {
    let swap = [(0, var(1)), (1, var(0))];
    substitutes(call(0, var(0), var(1)), &swap, call(0, var(1), var(0)));
    substitutes(call(0, var(0), var(7)), &swap, call(0, var(1), var(7)));
    // Bits are written together after substitution.
    substitutes(bits("1", var(0)), &[(0, bits("0", var(5)))], bits("10", var(5)));
    substitutes(bits("1", var(0)), &[(0, bits("0110", e()))], bits("10110", e()));
}

/// The bindings, if any, under which `p` is identical to `t`.
fn matches(p: Term, t: Term, expected: Option<&[(u32, Term)]>) {
    let mut s = Store::default();
    let expected = expected.map(|b| b.iter().map(|(x, u)| (*x, s.add(u))).collect::<Subst>());
    let (p, t) = (s.add(&p), s.add(&t));
    assert_eq!(s.pattern_match(p, t), expected);
}

#[test]
fn matching() {
    let zero = || bits("0", e());
    matches(bits("0", var(0)), bits("0110", e()), Some(&[(0, bits("110", e()))]));
    matches(bits("0", var(0)), zero(), Some(&[(0, e())]));
    matches(bits("0", var(0)), bits("1", e()), None);
    matches(bits("0", var(0)), e(), None);
    // The term's variables are not the pattern's.
    matches(bits("0", var(0)), var(0), None);
    matches(call(0, var(0), var(1)), call(0, var(1), zero()), Some(&[(0, var(1)), (1, zero())]));
    // A repeated variable must match identical terms.
    matches(call(0, var(0), var(0)), call(0, zero(), zero()), Some(&[(0, zero())]));
    matches(call(0, var(0), var(0)), call(0, bits("1", e()), zero()), None);
    matches(call(0, var(0), zero()), call(0, e(), bits("1", e())), None);
    matches(call(0, var(0), e()), call(1, e(), e()), None);
}

/// `f0 t t`, nested `n` deep around `t`: 2^n copies of `t` as a tree.
fn doubled(s: &mut Store, t: Id, n: usize) -> Id {
    (0..n).fold(t, |t, _| s.call(0, t, t))
}

#[test]
fn shared_subterms_are_visited_once() {
    let mut s = Store::default();
    let (v0, v1) = (s.var(0), s.var(1));
    let (p, t) = (doubled(&mut s, v0, 200), doubled(&mut s, v1, 200));
    assert_eq!(s.subst(p, &Subst::from_iter([(0, v1)])), t);
    assert_eq!(s.pattern_match(p, t), Some(Subst::from_iter([(0, v1)])));
    assert!(s.all(t, |_| true));
    // Stuck on `v1` throughout, so already normal.
    assert_eq!(normalize(&mut s, &[[v1, v0, v0]], &mut Memo::default(), t), t);
}

#[test]
fn long_runs_of_bits_need_no_stack() {
    let mut s = Store::default();
    let n = 200_000;
    let (long, v0, e) = (vec![true; n], s.var(0), s.e());
    let open = s.add(&var(0).after(long.clone()));
    let closed = s.add(&Term::literal(long));
    let path = vec![Step::S; n];
    assert_eq!(s.subst(open, &Subst::from_iter([(0, e)])), closed);
    assert_eq!(s.pattern_match(open, closed), Some(Subst::from_iter([(0, e)])));
    let (part, context) = s.focus(open, &path).unwrap();
    assert_eq!(part, v0);
    assert_eq!(context.fill(&mut s, e), closed);
    assert_eq!(normalize(&mut s, &[], &mut Memo::default(), open), open);
}

#[test]
fn collecting_keeps_exactly_what_roots_need() {
    let mut s = Store::default();
    let kept = [call(2, bits("01", var(0)), bits("0110", e())), bits("110", e()), var(7)];
    let dropped = [call(2, var(0), var(7)), bits("0110", var(7)), call(3, e(), e())];
    let mut roots = Vec::new();
    for (k, d) in kept.iter().zip(&dropped) {
        s.add(d);
        roots.push(s.add(k));
    }
    let moved = s.collect(roots.iter().copied());
    // Nothing is left but the kept terms and their parts...
    let mut fresh = Store::default();
    kept.iter().for_each(|t| _ = fresh.add(t));
    assert_eq!(s.len(), fresh.len());
    // ...at the indices reported, where adding them again finds them.
    for (t, old) in kept.iter().zip(roots) {
        assert_eq!(Some(s.add(t)), moved.get(old));
    }
    assert_eq!(s.len(), fresh.len());
}

#[test]
fn the_memo_survives_a_collection() {
    // f0 is append. The first terms are garbage, so that collecting moves the rest.
    let mut s = Store::default();
    s.add(&call(9, bits("0011", var(8)), bits("1010", var(9))));
    let step = |b| bits(b, call(0, var(0), var(1)));
    let def = [var(1), step("0"), step("1")].map(|t| s.add(&t));
    let (t, normal) = (call(0, bits("01", e()), bits("10", var(5))), bits("0110", var(5)));
    let mut memo = Memo::default();
    let old = s.add(&t);
    let v = normalize(&mut s, &[def], &mut memo, old);
    for keep_result in [true, false] {
        let (mut s, mut memo) = (s.clone(), memo.clone());
        let roots = def.into_iter().chain([old]).chain(keep_result.then_some(v));
        let moved = s.collect(roots);
        memo.update(&moved);
        let def = def.map(|t| moved.get(t).unwrap());
        let result = normalize(&mut s, &[def], &mut memo, moved.get(old).unwrap());
        assert_eq!(result, s.add(&normal));
    }
}

#[test]
fn the_memo_forgets_collected_terms() {
    // f0 is append. Normalize a term with v8, then collect it, so that v9
    // and the next term take over the indices the memo knew v8 and it by.
    let mut s = Store::default();
    let step = |b| bits(b, call(0, var(0), var(1)));
    let def = [var(1), step("0"), step("1")].map(|t| s.add(&t));
    let term = |x| call(0, bits("0", var(x)), e());
    let normal = |x| bits("0", call(0, var(x), e()));
    let (mut memo, empty) = (Memo::default(), s.e());
    let v8 = s.var(8);
    let old = s.add(&term(8));
    assert_eq!(normalize(&mut s, &[def], &mut memo, old), s.add(&normal(8)));
    let v9 = s.var(9);
    let moved = s.collect(def.into_iter().chain([empty, v9]));
    memo.update(&moved);
    assert_eq!(moved.get(v9), Some(v8), "v9 took over v8's index");
    let new = s.add(&term(9));
    assert_eq!(new, old, "and the new term the old one's");
    // Something else takes the old result's index, so a stale answer is wrong.
    s.var(7);
    let def = def.map(|t| moved.get(t).unwrap());
    assert_eq!(normalize(&mut s, &[def], &mut memo, new), s.add(&normal(9)));
}

/// Appending `n` bits to `v0`, one unfolding per command, then a `qed` of
/// the last theorem and one of the first, which `first` says how to state.
fn chain(n: usize, first: Term) -> Vec<bool> {
    let lit = |k: usize| Term::literal(vec![true; k]);
    let ones = |k: usize, t: Term| t.after(vec![true; k]);
    let step = |b| bits(b, call(0, var(0), var(1)));
    let mut program = vec![Command::Define([var(1), step("0"), step("1")])];
    let start = call(0, lit(n), var(0));
    for i in 0..=n {
        let fact = match i {
            0 => Fact::Term(start.clone()),
            _ => Fact::Eqn(Eqn::Thm(i as u32 - 1)),
        };
        let path = [Step::B].into_iter().chain(vec![Step::S; i]).collect();
        let case = if i < n { Case::One } else { Case::E };
        program.push(Command::Rewrite(fact, path, Some(Eqn::Fn(0, case))));
    }
    program.push(Command::Qed(Eqn::Thm(n as u32), start.clone(), ones(n, var(0))));
    program.push(Command::Qed(Eqn::Thm(0), start, first));
    to_program(&program)
}

#[test]
fn a_long_proof_outlives_its_early_terms() {
    // Long enough to collect many times over, in any build, while the first
    // theorem is still needed.
    let n = 600;
    let first = |k| call(0, Term::literal(vec![true; k]), var(0)).after([true]);
    assert_eq!(check_bits(&chain(n, first(n - 1))), Ok(()));
    assert!(check_bits(&chain(n, first(n - 2))).is_err());
}

#[test]
fn bits_are_the_same_however_they_are_grouped() {
    // Around the lengths where bits move between the word and the table.
    let mut s = Store::default();
    for n in [0, 1, 62, 63, 64, 65, 127, 128, 129, 200] {
        let bits: Vec<bool> = (0..n).map(|i| (i * 7 + i / 3) % 5 < 2).collect();
        for tail in [e(), var(3), call(1, e(), var(2))] {
            let t = s.add(&tail.clone().after(bits.clone()));
            // Taken apart from the front, one bit at a time...
            let mut rest = t;
            for (i, &b) in bits.iter().enumerate() {
                let suffix = s.add(&tail.clone().after(bits[i + 1..].to_vec()));
                assert_eq!(s.node(rest), Node::Bit(b, suffix), "bit {i} of {n}");
                rest = suffix;
            }
            assert_eq!(rest, s.add(&tail));
            // ...and put back together from the end.
            let again = bits.iter().rev().fold(rest, |t, &b| s.bit(b, t));
            assert_eq!(again, t);
            // Changing any bit makes a different term.
            for i in 0..n {
                let mut other = bits.clone();
                other[i] = !other[i];
                assert_ne!(s.add(&tail.clone().after(other)), t, "bit {i} of {n}");
            }
        }
    }
}

#[test]
fn decoded_commands_are_checked_too() {
    let mut program = vec![Command::Rewrite(Fact::Term(var(0)), vec![Step::B], None)];
    crate::check_commands(program.clone()).unwrap();
    program.push(Command::Qed(Eqn::Thm(0), var(0), e()));
    let err = crate::check_commands(program.clone()).unwrap_err();
    assert_eq!(check_bits(&to_program(&program)).unwrap_err(), err);
}

/// The bits of `f0 f0 ... f0 END e ... e`, with n calls, nested in their first
/// arguments, or `f0 e f0 e ... END`, nested in their second.
fn nested(n: usize, first: bool, end: &str) -> Vec<bool> {
    let (call, e, end) = (to_bits("11 0"), to_bits("00"), to_bits(end));
    let before = if first { call } else { [call, e.clone()].concat() };
    let after = if first { e } else { Vec::new() };
    [before.repeat(n), end, after.repeat(n)].concat()
}

#[test]
fn deep_nesting_needs_no_stack() {
    // Each of these goes through every step that handles a term: decoding,
    // storing, normalizing, matching, substituting, induction, and freeing.
    // A test thread's stack is 2 MB, so recursion would overflow it.
    let n = 300_000;
    let v0 = "10 0";
    let v1 = "10 11 0";
    for first in [true, false] {
        let deep = |end| nested(n, first, end);
        let bits = |s: &str| to_bits(s);
        // `define v1 v1 v1`, so f0 is stuck on a variable.
        let define = [bits("00"), bits(v1), bits(v1), bits(v1)].concat();
        // `define DEEP e e`, whose base has all the calls.
        let define_deep = [bits("00"), deep(v1), bits("00 00")].concat();
        // Normalize the term, then rewrite `f1 e v1` with its equation, f1@e.
        let normalize = [bits("01 0"), deep(v0), bits("11 00 1")].concat();
        let unfold = [bits("01 0 11 11 0 00"), bits(v0), bits("11 00 0 0 11 0 0")].concat();
        // `induct f1 v2 e ...` needs f1's base with v1 replaced, which isn't e.
        let v2 = "10 10 11 0";
        let induct = [bits("10 11 0"), bits(v2), bits("00"), bits("0 00 0 00 0 00")].concat();
        let program = [define, define_deep, normalize, unfold].concat();
        assert_eq!(check_bits(&program), Ok(()));
        let error = check_bits(&[program, induct].concat()).unwrap_err();
        assert!(error.contains("a case doesn't state"), "{error}");

        let program = [bits("01 0"), deep(v0), bits("11 00 1")].concat();
        let commands = decode(&program).unwrap();
        assert_eq!(to_program(&commands), program);
        let mut s = Store::default();
        let Command::Rewrite(Fact::Term(t), ..) = &commands[0] else { panic!() };
        let id = s.add(t);
        assert_eq!(to_program(&[Command::Rewrite(
            Fact::Term(s.term(id)), vec![Step::B], None,
        )]), program);
    }
}

#[test]
fn deeply_nested_recursive_calls() {
    // f0's step1 calls itself inside many other calls, so the induction
    // hypothesis goes that deep too: `define v1 v0 f0 v0 f0 v0 ... v1`.
    let n = 300_000;
    let own = to_bits("11 0 10 0");
    let step1 = [own.repeat(n), to_bits("10 11 0")].concat();
    let define = [to_bits("00 10 11 0 10 0"), step1].concat();
    // `induct f0 v1 e e e e` fails, after making the hypothesis.
    let induct = to_bits("10 0 10 11 0 00 0 00 0 00 0 00");
    let error = check_bits(&[define, induct].concat()).unwrap_err();
    assert!(error.contains("a case doesn't state"), "{error}");
}

#[test]
fn the_index_finds_what_a_map_does() {
    // Random items, many of them repeated, in a table that starts small and is
    // cleared now and then. Multiples of a power of two are hard on a hash.
    let mut random = 0x2545_f491_4f6c_dd1du64;
    let mut index = Index::default();
    for (range, scale) in [(50, 1), (5000, 1), (5000, 1 << 20), (300, u64::MAX / 300)] {
        let (mut list, mut map) = (Vec::<u64>::new(), std::collections::HashMap::new());
        for _ in 0..20_000 {
            random ^= random << 13;
            random ^= random >> 7;
            random ^= random << 17;
            let item = (random >> 20) % range * scale;
            let found = index.find_or_add(&item, &list);
            assert_eq!(found, map.get(&item).copied(), "{item}");
            if found.is_none() {
                map.insert(item, list.len() as u32);
                list.push(item);
            }
        }
        assert_eq!(list.len(), map.len());
        index.clear();
    }
}

#[test]
fn a_table_does_what_a_map_does() {
    let mut seed = 0x2545_f491_4f6c_dd1d;
    let mut table = Table::default();
    let mut map = std::collections::HashMap::new();
    for round in 0..50_000u64 {
        let key = random(&mut seed, 3000);
        assert_eq!(table.get(&key), map.get(&key).copied(), "{key}");
        if random(&mut seed, 2) == 0 {
            table.insert(key, round);
            map.insert(key, round);
        }
        if round % 9000 == 8999 {
            // Drop some entries, and change the keys and values of the rest.
            let change = |k: u64, v: u64| (k % 3 > 0).then_some((k * 7 % 3001, v + 1));
            table.change(change);
            map = map.into_iter().filter_map(|(k, v)| change(k, v)).collect();
        }
        if round == 30_000 {
            table.clear();
            map.clear();
        }
        assert_eq!(table.len(), map.len());
    }
}

#[test]
fn the_index_only_trusts_the_list() {
    // An item is found only where the list has it, whatever its hash says.
    let mut index = Index::default();
    assert_eq!(index.find_or_add(&7u64, &[0u64; 0]), None);
    assert_eq!(index.find_or_add(&7u64, &[7u64]), Some(0));
    assert_eq!(index.find_or_add(&7u64, &[8u64]), None);
}

/// Random numbers below n.
fn random(seed: &mut u64, n: u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    (*seed >> 20) % n
}

/// Random definitions that a leap may help with, after four that aren't
/// random: `f0 x p` puts x's first bit in front of p, `f1 x e` is x without it,
/// `f2 x p` is x followed by p, and `f3 x p` is x, x reversed, and p.
///
/// The rest go through their first argument, and may also look at the bits of
/// their second, change it, and call earlier ones. To keep results from getting
/// enormous, a step calls its own function once, and uses v1 about once.
fn random_definitions(seed: &mut u64) -> Vec<[Term; 3]> {
    let mut defs = vec![
        [var(1), bits("0", var(1)), bits("1", var(1))],
        [e(), var(0), var(0)],
        [var(1), bits("0", call(2, var(0), var(1))), bits("1", call(2, var(0), var(1)))],
        [var(1), bits("0", call(3, var(0), bits("0", var(1)))),
         bits("1", call(3, var(0), bits("1", var(1))))],
    ];
    let few = |seed: &mut u64| -> Vec<bool> {
        (0..random(seed, 4).saturating_sub(1)).map(|_| random(seed, 2) == 1).collect()
    };
    for n in 4..8u32 {
        // Something in front of t: an earlier function of v0, or a bit of v1.
        let wrap = |seed: &mut u64, mut t: Term| {
            for _ in 0..random(seed, 3) {
                t = match random(seed, 3) {
                    0 => call(0, call(1, var(1), e()), t),
                    1 => call(0, var(1), t),
                    _ => {
                        let f = 2 + random(seed, u64::from(n - 2)) as u32;
                        call(f, var(0).after(few(seed)), t)
                    }
                };
                t = t.after(few(seed));
            }
            t
        };
        let step = |seed: &mut u64| {
            // The next second argument: v1, or without its first bit, or with
            // the first bit of the rest of the input in front.
            let next = [var(1), call(1, var(1), e()), call(0, var(0), var(1))];
            let next = next[random(seed, 3) as usize].clone();
            let next = next.after(few(seed));
            let last = [var(1), e()][random(seed, 2) as usize].clone();
            let last = wrap(seed, last);
            let t = if random(seed, 6) > 0 { call(n, var(0), next) } else { last };
            let t = t.after(few(seed));
            wrap(seed, t)
        };
        let (step0, step1) = (step(seed), step(seed));
        let base = [var(1), e(), call(0, var(1), e())][random(seed, 3) as usize].clone();
        defs.push([base.after(few(seed)), step0, step1]);
    }
    defs
}

#[test]
fn leaps_change_nothing() {
    let mut seed = 0x9e37_79b9_7f4a_7c15;
    let (mut used, mut differ) = (0, 0);
    for _ in 0..150 {
        let mut s = Store::default();
        let mut defs: Vec<[Id; 3]> = random_definitions(&mut seed)
            .iter()
            .map(|bodies| bodies.each_ref().map(|t| s.add(t)))
            .collect();
        let (mut with, mut without) = (Memo::default(), Memo::default());
        without.leaps.off = true;
        for round in 0..40 {
            // A call whose arguments are long, repeat themselves, and may have
            // variables, among them the ones that leaps use.
            let argument = |seed: &mut u64, most: u64| {
                let pattern: Vec<bool> =
                    (0..1 + random(seed, 9)).map(|_| random(seed, 2) == 1).collect();
                let len = random(seed, most) as usize;
                let tail = [e(), e(), var(0), var(1), var(2)][random(seed, 5) as usize].clone();
                tail.after(pattern.into_iter().cycle().take(len))
            };
            // Each function may call the one before for every bit.
            let n = random(&mut seed, 6) as usize;
            let most = [200, 200, 100, 40, 16, 10][n];
            let (a, b) = (argument(&mut seed, most), argument(&mut seed, 100));
            let t = s.add(&call(2 + n as u32, a, b));
            let plain = normalize(&mut s, &defs, &mut without, t);
            assert_eq!(normalize(&mut s, &defs, &mut with, t), plain, "{:?}", s.term(t));
            differ += usize::from(plain != t);
            if round % 10 == 9 {
                // Collect everything but the definitions and the leaps.
                let roots: Vec<Id> = defs.iter().flatten().copied().collect();
                let moved = s.collect(roots.into_iter().chain(with.leaps.roots()));
                for t in defs.iter_mut().flatten() {
                    *t = moved.get(*t).unwrap();
                }
                with.update(&moved);
                without = Memo::default();
                without.leaps.off = true;
            }
        }
        assert_eq!(without.leaps.used, 0);
        used += with.leaps.used;
    }
    assert!(used > 5000 && differ > 5000, "{used} leaps, {differ} unfolded");
}

#[test]
fn a_leap_must_not_duplicate_a_shared_recursive_call() {
    // f1 e x = f0 x x. Unfolding f1 around the recursive call of f2
    // duplicates it, even though each step of f2 has only one such call.
    let mut s = Store::default();
    let recurse = call(2, var(0), call(0, var(0), e()));
    let defs = [
        [var(1), var(1), var(1)],
        [call(0, var(1), var(1)), e(), e()],
        [e(), recurse.clone(), call(1, e(), recurse)],
    ].map(|body| body.each_ref().map(|t| s.add(t)));
    let mut memo = Memo::default();
    let byte = "00000001";
    for b in [e(), bits("1", e())] {
        let t = s.add(&call(2, bits(byte, e()), b));
        assert_eq!(normalize(&mut s, &defs, &mut memo, t), s.e());
    }
    let t = s.add(&call(2, bits(&byte.repeat(16), e()), e()));
    memo.applications = 0;
    assert_eq!(normalize(&mut s, &defs, &mut memo, t), s.e());
    // A shared call per bit is cheap. Two per byte, recursively, cost 2^16.
    assert!(memo.applications < 1024, "{} applications", memo.applications);
}

#[test]
fn a_warm_leap_cache_does_not_force_an_unused_argument() {
    let mut s = Store::default();
    let defs = [
        [bits("1", e()), e(), e()],
        [e(), e(), call(1, var(0), call(0, var(1), e()))],
        [e(), call(2, var(0), bits("1", var(1))), e()],
    ].map(|body| body.each_ref().map(|t| s.add(t)));
    let expensive = (0..100).fold(e(), |t, _| call(0, t, e()));
    for f in [1, 2] {
        let mut memo = Memo::default();
        // For f1, specializing on 1 asks for more of v1, but step 0
        // ignores it. For f2, the leap on 0 prepends a bit to v1 and
        // recurses into a base case that ignores it.
        let prefix = if f == 1 { "1" } else { "0" };
        for b in [e(), bits("1", e())] {
            let t = s.add(&call(f, bits(prefix, e()), b));
            assert_eq!(normalize(&mut s, &defs, &mut memo, t), s.e());
        }
        let t = s.add(&call(f, bits("0", e()), expensive.clone()));
        memo.applications = 0;
        assert_eq!(normalize(&mut s, &defs, &mut memo, t), s.e());
        assert!(memo.applications < 10, "f{f} forced its argument");
    }
}

#[test]
fn direct_normalization_preserves_theorem_numbers_and_facts() {
    let mut checker = crate::Checker::default();
    let input = call(0, bits("1", e()), var(3));
    assert!(checker.normalize(&input).is_err());
    checker.run(&Command::Define([e(), var(0), var(1)])).unwrap();
    let rewrite = Command::Rewrite(Fact::Term(input.clone()), vec![Step::B], None);
    checker.run(&rewrite).unwrap();
    for i in 0..100 {
        let arg = bits(&format!("{i:b}"), e());
        let t = call(0, bits("1", e()), arg.clone());
        assert_eq!(checker.normalize(&t).unwrap(), arg);
    }
    let value = checker.normalize(&input).unwrap();
    assert_eq!(value, var(3));
    assert_eq!(checker.statement(Eqn::Thm(0)), Some((input.clone(), value.clone())));
    assert!(checker.statement(Eqn::Thm(1)).is_none());
    checker.run(&rewrite).unwrap();
    assert_eq!(checker.statement(Eqn::Thm(1)), Some((input, value)));
}

#[test]
fn command_slices_stop_at_the_first_incomplete_command() {
    let a = to_program(&[Command::Define([e(), e(), e()])]);
    let b = to_program(&[Command::Rewrite(Fact::Term(var(9)), vec![Step::B], None)]);
    let program = [a.as_slice(), b.as_slice(), &[false]].concat();
    let mut commands = crate::command_bits(&program);
    assert_eq!(commands.next(), Some(Ok(a.as_slice())));
    assert_eq!(commands.next(), Some(Ok(b.as_slice())));
    assert!(commands.next().unwrap().is_err());
    assert!(commands.next().is_none());
    assert!(crate::command_bits(&[]).next().is_none());
}

#[test]
fn strictness_through_recursion_requires_all_cases() {
    let mut s = Store::default();
    let step = |f| call(f, var(0), call(0, var(1), e()));
    let defs = [
        [e(), var(0), var(0)],
        // Drop a bit of v1 on every step, then return what is left.
        [var(1), step(1), step(1)],
        // The base case can discard the parameter.
        [e(), step(2), step(2)],
        // One recursive step can eventually reach the other, discarding step.
        [var(1), step(3), e()],
        // One step directly inspects the parameter, the other ignores it.
        [e(), call(0, var(1), call(4, var(0), e())), e()],
    ].map(|body| body.each_ref().map(|t| s.add(t)));
    let mut memo = Memo::default();
    memo.leaps.plan(&s, &defs);
    assert_eq!(memo.leaps.plan_for(1).strict, [true, true]);
    assert_eq!(memo.leaps.plan_for(2).strict, [false, false]);
    assert_eq!(memo.leaps.plan_for(3).strict, [false, false]);
    assert_eq!(memo.leaps.plan_for(4).strict, [true, false]);
}
