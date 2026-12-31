//! Taking names and numbers out of a text undoes putting them in: the first pass of `parse`, and
//! the second one of `print`.

use crate::raw_text::numerals::Numerals;
use crate::strings::{Strings, and, app, inside_if, not, tagged, yes};
use bloop::{Command, Tail, Term};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{MISTAKE, PRINTER, WIDTH, code, marks};
use bloop_prove::*;
use bloop_raw_text::functions::{CODE, DECIMAL, EQUAL, REVAPP, STARTS1, SUCC, TAIL, UNPAIR};

/// What a function that goes over characters has at the start of one: a 1 for each bit that
/// comes before the last one, and a 0. After that come the bits that were read, the last one
/// first. So it's always 8 bits.
const FIRST_BIT: &str = "11111110";

/// Where `take_out` is: at the start of a word, or in one that isn't special. In a name that is given, and after the dot in that of a function or
/// theorem that is used.
const AT_WORD: &str = "0000";
const BITS: &str = "0011";
const OTHER: &str = "0101";
const NAME: &str = "0010";
const FUNCTION: &str = "1000";
const THEOREM: &str = "1001";
const DIGITS: &str = "1010";

pub fn prove() -> Vec<Command> {
    let definitions = bloop_named_text::definitions();
    let mut p = Prover::new(definitions.clone());
    let s = Strings::new(&mut p);
    p.prove_rule(&call(OR, &V0, &E), &V0, &[(0, 1)]);
    names(&mut p, s);
    // What this uses about numbers takes them apart, so it's only for this.
    let numbers = p.with_local_rules(|p| {
        let known = numbers(p, s);
        any_number(p, s, &known)
    });
    let names = whole_names(&mut p, s);
    let lists = p.with_local_rules(|p| crate::list::theorems(p, s));
    let mut facts = with_lists(&mut p, s, &names, &lists);
    facts.push(under_more(&mut p, &numbers));
    facts.into_iter().for_each(|t| p.rule(t));
    whole_text(&mut p, s);
    p.finish(definitions.len()).program
}

fn names(p: &mut Prover, s: Strings) {
    // What comes after an index code.
    let f = p.define(|f| [V1, call(f, &V0, &V1), call(f, &V0, &V1)]);
    p.both_rule(f, &V1, &one(AFTER_CODE, &s.pair(&V0, &V1)), &V1, &[]);
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));

    // For a name whose characters have 7 bits: the 8th one is always 0, and `spell` writes it.
    // v1 says how many of them are left in a character, from 7 to 1. Then it has the ones that
    // were read, the last one first, the text after the name, and the data of `take_out`.
    let (read, rest) = (part(&V0), after(&V0));
    let table = |p: &mut Prover, row: &dyn Fn(usize) -> Term| {
        let rows: Vec<_> = (1..8).map(|left| (format!("{left:03b}"), row(left))).collect();
        let f = p.table(&rows, &subst(&row(7), &[(0, E)]));
        one(f, &V1)
    };
    let here = table(p, &|left| match left {
        7 => lit(FIRST_BIT, &E),
        _ => lit(&format!("{}0", "1".repeat(left)), &read),
    });
    let spelled = table(p, &|left| lit(&"1".repeat(8 - left), &E));
    let so_far = table(p, &|left| if left == 7 { E } else { read.clone() });
    let (text, data) = (table(p, &|_| part(&rest)), table(p, &|_| after(&rest)));
    let at_start = table(p, &|left| if left == 7 { yes() } else { E });
    let with = |b: &str, left: usize| if left == 7 { lit(b, &E) } else { lit(b, &read) };
    let fine = ["0", "1"].map(|b| table(p, &|left| {
        if left > 1 { yes() } else { one(NAMES_IS_CHARACTER, &with(b, left)) }
    }));
    let allowed = call(NAMES_CHARACTERS, &V0, &here);
    let spell = call(NAMES_SPELL, &V0, &spelled);

    let start = lit(FIRST_BIT, &E);
    let take = |text: &Term, at: &Term, state: &str, data: &Term| {
        call(MARKS_TAKE_OUT, text, &app(at, &lit(state, data)))
    };
    // If `take_out` collects the characters, they are added to its data, each once it's complete.
    for (state, collects) in [(FUNCTION, true), (THEOREM, true), (NAME, false)] {
        let added = |read: &Term, data: &Term| {
            if collects { app(&one(CODE, read), data) } else { data.clone() }
        };
        // The last bit of a character, where only it matters what the others were. v0 has those,
        // v1 is the text after them, v2 the data, and v3 another condition.
        for b in ["0", "1"] {
            let when = |t: &Term| and(&one(NAMES_IS_CHARACTER, &lit(b, &V0)), &and(&V3, &tagged(t)));
            let now = take(&lit(&format!("{b}0"), &V1), &lit("10", &V0), state, &V2);
            let then = take(&V1, &start, state, &added(&lit(b, &V0), &V2));
            let t = p.prove(&when(&now), &when(&then), &[(0, 7)]);
            let t = p.simplify(&t);
            p.rule(t);
        }
        let next = ["0", "1"].map(|b| table(p, &|left| {
            let read = with(b, left);
            let (text, data) = (part(&rest), after(&rest));
            let (left, read, data) = match left {
                1 => (7, E, added(&read, &data)),
                _ => (left - 1, read, data),
            };
            lit(&format!("{left:03b}"), &s.pair(&read, &s.pair(&text, &data)))
        }));
        let f = p.define(|f| {
            let step = |b: usize| and(&fine[b], &call(f, &V0, &next[b]));
            [and(&at_start, &tagged(&take(&text, &start, state, &data))), step(0), step(1)]
        });
        let l = and(&allowed, &tagged(&take(&app(&spell, &text), &here, state, &data)));
        let all = call(REVAPP, &V0, &so_far);
        let r = and(&allowed, &tagged(&take(&text, &start, state, &added(&all, &data))));
        let t = p.both(f, &V1, &l, &r, &[(1, 3)]);
        // From the start of a character.
        let t = p.inst(&t, &[(1, lit("1110", &s.pair(&V2, &V3)))]);
        let t = p.simplify(&t);
        p.rule(t);
    }
}

/// The numbers of variables come through as well.
///
/// This gives what is proved, for 0 and for others.
fn numbers(p: &mut Prover, s: Strings) -> Vec<Thm> {
    let n = Numerals::new(p, s);
    let take = |text: &Term, data: &Term| {
        call(MARKS_TAKE_OUT, text, &lit(&format!("{FIRST_BIT}{DIGITS}"), data))
    };
    n.read_digits(p, take);
    // The value of the digits is that of all of them.
    let t = p.induct(n.value, &V1, &one(MARKS_VALUE, &V0), &[]);
    let t = p.inst(&t, &[(1, E)]);
    p.rule_back(&t);
    // v1 is the text after the space, and v2 the tables.
    let space: String = (0..8).map(|i| if b' ' >> i & 1 == 1 { '1' } else { '0' }).collect();
    [E, app(&V0, &yes())].iter().map(|number| {
        let text = app(&one(DECIMAL, number), &lit(&space, &V1));
        p.simp(&take(&text, &lit("0", &V2)))
    }).collect()
}

/// The bits of some characters.
fn bytes(text: &[u8]) -> String {
    text.iter().flat_map(|c| (0..8).map(move |i| if c >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// A name that is used comes out as the mark for its number, if looking it up gives that. And
/// one that is given comes out as the mark for that.
fn whole_names(p: &mut Prover, s: Strings) -> Vec<Thm> {
    // Reversing something twice changes nothing.
    let rev = |x: &Term| one(s.rev, x);
    for b in ["0", "1"] {
        let f = p.define(|f| {
            let more = |c: &str| app(&call(f, &V0, &V1), &lit(c, &E));
            [lit(b, &E), more("0"), more("1")]
        });
        p.both_rule(f, &V1, &rev(&app(&V0, &lit(b, &E))), &lit(b, &rev(&V0)), &[]);
    }
    let f = p.define(|f| [E, lit("0", &call(f, &V0, &V1)), lit("1", &call(f, &V0, &V1))]);
    p.both_rule(f, &V1, &rev(&rev(&V0)), &V0, &[]);

    // v0 is the name, v1 its number, v2 the text after it, and v3 the tables.
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    let take = |text: &Term, state: &str| {
        call(MARKS_TAKE_OUT, text, &lit(&format!("{FIRST_BIT}{state}0"), &V3))
    };
    let spelled = |next: u8| app(&call(NAMES_SPELL, &V0, &lit("0", &E)), &lit(&bytes(&[next]), &V2));
    let marked = |mark: u8, n: &Term, next: u8, state: &str| {
        let end = lit(&bytes(&[marks::END, next]), &take(&V2, state));
        lit(&bytes(&[mark]), &app(&one(MARKS_OF_NUMBER, n), &end))
    };
    let mut all = Vec::new();
    for (mark, fine, next, state) in [
        (marks::CALL, NAMES_FINE_FUNCTION, b' ', AT_WORD),
        (marks::EQUATION, NAMES_FINE_FUNCTION, b'@', OTHER),
        (marks::THEOREM, NAMES_FINE_THEOREM, b' ', AT_WORD),
    ] {
        let table = if mark == marks::THEOREM { after(&V3) } else { part(&V3) };
        let look_up = call(LIST_LOOK_UP, &V0, &table);
        let is_right = call(EQUAL, &look_up, &lit("1", &V1));
        let fine = |t: &Term| and(&one(fine, &V0), &tagged(t));
        // First it comes out with the number that looking it up gives.
        let (l, r) = (fine(&take(&spelled(next), AT_WORD)), fine(&marked(mark, &tail(&look_up), next, state)));
        let t = p.prove(&l, &r, &[(0, 7)]);
        let t = p.within(&and(&is_right, &HOLE), &t);
        // Then that is the right one.
        let same = p.replace();
        let same = p.inst(&same, &[(0, look_up.clone()), (1, lit("1", &V1))]);
        let inside = fine(&marked(mark, &tail(&HOLE), next, state));
        let same = inside_if(p, OR, &is_right, &look_up, &lit("1", &V1), &same, &inside);
        let t = p.trans(&t, &same);
        let t = p.simplify(&t);
        all.push(t);
    }
    // And a name that is given comes out as the mark for that.
    let fine = |t: &Term| and(&one(NAMES_FINE, &V0), &tagged(t));
    let r = lit(&bytes(&[marks::GIVEN, b' ']), &take(&V2, AT_WORD));
    all.push(p.prove(&fine(&take(&spelled(b' '), NAME)), &fine(&r), &[(0, 7)]));
    all
}

/// The fact about numbers for any number without zeros at its end.
fn any_number(p: &mut Prover, s: Strings, known: &[Thm]) -> Thm {
    // One that isn't 0 is something and then a 1. Here, v1 has the bit before v0, so that there
    // always is one.
    let bit = p.table(&[("0".into(), lit("0", &E)), ("1".into(), lit("1", &E))], &lit("0", &E));
    let bit = one(bit, &V1);
    let (zero, a_one) = (lit("0", &E), lit("1", &E));
    let before_last = p.define(|f| {
        let more = |b: &Term| app(&bit, &call(f, &V0, b));
        [E, more(&zero), more(&a_one)]
    });
    let ends_in_1 = p.define(|f| [one(STARTS1, &V1), call(f, &V0, &zero), call(f, &V0, &a_one)]);
    let ends_in_1 = call(ends_in_1, &V0, &V1);
    let number = app(&bit, &V0);
    let Tail::Call(ends, ..) = ends_in_1.tail else { unreachable!() };
    let is_plain = p.both(ends, &V1, &one(PLAIN_NUMBER, &number), &ends_in_1, &[(1, 1)]);
    let f = p.define(|f| {
        let more = |b: &Term| call(s.then, &call(f, &V0, b), &bit);
        [and(&one(STARTS1, &V1), &tagged(&yes())), more(&zero), more(&a_one)]
    });
    let split = app(&call(before_last, &V0, &V1), &yes());
    let l = and(&ends_in_1, &tagged(&split));
    let t = p.both(f, &V1, &l, &and(&ends_in_1, &tagged(&number)), &[(1, 1)]);
    let back = p.sym(&is_plain);
    p.rule(back);
    // So the fact holds for it, for either first bit.
    let [none, others] = known else { unreachable!() };
    p.prove_rule(&one(TAIL, &and(&V0, &tagged(&V1))), &and(&V0, &V1), &[(0, 1)]);
    for b in [zero, a_one] {
        let t = p.inst(&t, &[(1, b.clone())]);
        let same = p.within(&one(TAIL, &HOLE), &t);
        let same = p.simplify(&same);
        // Both sides of the fact, for a number in the hole.
        let sides = [&others.l, &others.r].map(|t| {
            let ends = app(&V0, &yes());
            replace(t, &ends, &HOLE)
        });
        let number = Term { bits: b.bits.clone(), tail: Tail::Var(0) };
        let split = subst(&split, &[(1, b.clone())]);
        let plain = one(PLAIN_NUMBER, &number);
        let from = p.prove(&and(&plain, &split), &same.l, &[]);
        let to = p.prove(&and(&plain, &number), &same.r, &[]);
        let to = p.sym(&to);
        let same = p.trans(&from, &same);
        let same = p.trans(&same, &to);
        let [taken, marked] = sides.map(|side| {
            inside_if(p, OR, &plain, &split, &number, &same, &tagged(&side))
        });
        let taken = p.sym(&taken);
        let known = p.inst(others, &[(0, call(before_last, &V0, &b))]);
        let known = p.within(&and(&plain, &tagged(&HOLE)), &known);
        let between = p.prove(&taken.r, &known.l, &[]);
        let t = p.trans(&taken, &between);
        let t = p.trans(&t, &known);
        let between = p.prove(&t.r, &marked.l, &[]);
        let t = p.trans(&t, &between);
        let t = p.trans(&t, &marked);
        let t = p.simplify(&t);
        p.rule(t);
    }
    p.rule(none.clone());
    let when = |t: &Term| and(&one(PLAIN_NUMBER, &V0), &tagged(t));
    let ends = app(&V0, &yes());
    let [l, r] = [&others.l, &others.r].map(|t| when(&replace(t, &ends, &V0)));
    let t = p.prove(&l, &r, &[(0, 1)]);
    t
}

/// The same under two more conditions, v4 and v5, after those that it has.
fn under_more(p: &mut Prover, t: &Thm) -> Thm {
    let more = |t: &Term| and(&V4, &and(&Term::var(5), t));
    // What is after the conditions, and those.
    fn split(t: &Term) -> (Vec<Term>, Term) {
        match &t.tail {
            Tail::Call(0, c, rest) if t.bits.is_empty() => {
                let (mut all, last) = split(rest);
                all.insert(0, c.as_ref().clone());
                (all, last)
            }
            _ => (Vec::new(), t.clone()),
        }
    }
    let (conditions, _) = split(&t.l);
    let vars: Vec<_> = (6..).map(Term::var).take(conditions.len()).collect();
    let splits: Vec<_> = (4..6 + conditions.len() as u32).map(|x| (x, 1)).collect();
    let all = |t: &Term| vars.iter().rfold(t.clone(), |t, c| and(c, &t));
    // It doesn't matter in which order they are.
    let moved = |p: &mut Prover, rest: &Term| {
        let t = p.prove(&all(&more(&V0)), &more(&all(&V0)), &splits);
        let mut with: Vec<_> = (6..).zip(conditions.iter().cloned()).collect();
        with.push((0, rest.clone()));
        p.inst(&t, &with)
    };
    let (from, to) = (moved(p, &split(&t.l).1), moved(p, &split(&t.r).1));
    let t = p.within(&more(&HOLE), t);
    let t = p.trans(&from, &t);
    let to = p.sym(&to);
    p.trans(&t, &to)
}

fn tail(t: &Term) -> Term {
    one(TAIL, t)
}

/// `l = r` for some conditions, whatever they are: they only have to be the same ones, in any
/// order and number. If one is a part of another, that comes first.
fn same_conditions(p: &mut Prover, l: &Term, r: &Term, conditions: &[&Term]) -> Thm {
    let var = |i: usize| Term::var(10 + i as u32);
    let general = |t: &Term| {
        conditions.iter().enumerate().fold(t.clone(), |t, (i, c)| replace(&t, c, &var(i)))
    };
    let splits: Vec<_> = (0..conditions.len()).map(|i| (10 + i as u32, 1)).collect();
    let t = p.prove(&general(l), &general(r), &splits);
    let with: Vec<_> = conditions.iter().enumerate().map(|(i, c)| (10 + i as u32, (*c).clone())).collect();
    p.inst(&t, &with)
}

/// What the lists are: all names, then those of functions, and then those of theorems.
struct Lists {
    all: Term,
    functions: Term,
    theorems: Term,
}

fn lists_in(x: &Term) -> Lists {
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    Lists { all: part(x), functions: part(&after(x)), theorems: after(&after(x)) }
}

/// The tables for those, as `parse` has them.
fn tables_for(s: Strings, x: &Term) -> Term {
    let lists = lists_in(x);
    s.pair(&one(LIST_TABLE_FOR, &lists.functions), &one(LIST_TABLE_FOR, &lists.theorems))
}

/// The facts about whole names, if all lists are fine and there is a name: for one that is used,
/// and for one that is given, after each keyword. v4 and v5 are more conditions.
fn with_lists(p: &mut Prover, s: Strings, names: &[Thm], known: &[Thm]) -> Vec<Thm> {
    // The lists. Other numbers are for what the steps below need.
    let x = Term::var(20);
    let lists = lists_in(&x);
    let fine = one(LISTS_ARE_FINE, &x);
    let parts = [
        one(LIST_ALL_DIFFERENT, &lists.functions), one(LIST_ALL_DIFFERENT, &lists.theorems),
        one(NAMES_ALL_FUNCTIONS, &lists.functions), one(NAMES_ALL_THEOREMS, &lists.theorems),
        one(NAMES_ALL, &lists.all),
    ];
    let all_parts = parts[..4].iter().rfold(parts[4].clone(), |t, c| and(c, &t));
    let is_parts = p.prove(&fine, &all_parts, &[(20, 1)]);
    let [_, _, back, of_functions, of_theorems, of_all] = known else { unreachable!() };
    let table = p.prove(&one(LIST_TABLE_FOR, &V1), &s.pair(&one(LIST_TABLE, &V1), &V1), &[(1, 1)]);
    let mut all = Vec::new();
    for (i, name) in names.iter().enumerate() {
        let is_given = i == 3;
        let (list, k, of) = match i {
            0 | 1 => (&lists.functions, 0, of_functions),
            2 => (&lists.theorems, 1, of_theorems),
            _ => (&lists.all, 2, of_all),
        };
        let item = call(LIST_ITEM, &V1, list);
        let plain = one(PLAIN_NUMBER, &V1);
        // What is known of this name.
        let name_is_fine = one([NAMES_FINE_FUNCTION, NAMES_FINE_THEOREM, NAMES_FINE][k], &item);
        let of = p.inst(of, &[(0, V1), (1, list.clone())]);
        let found = call(EQUAL, &call(LIST_LOOK_UP, &item, &one(LIST_TABLE_FOR, list)), &lit("1", &V1));
        let used = and(&plain, &item);
        let (known_here, right) = if is_given {
            (item.clone(), name_is_fine.clone())
        } else {
            (used, and(&found, &name_is_fine))
        };
        let atoms: Vec<&Term> = parts.iter().chain([&found, &name_is_fine, &plain, &item]).collect();
        let is = |t: &Term| and(&all_parts, &and(&known_here, &and(t, &yes())));
        // It's fine, since all are.
        let others = if is_given { all_parts.clone() } else { and(&all_parts, &plain) };
        let of = p.within(&and(&others, &HOLE), &of);
        let from = same_conditions(p, &is(&name_is_fine), &of.l, &atoms);
        let to = same_conditions(p, &of.r, &is(&yes()), &atoms);
        let t = p.trans(&from, &of);
        let mut is_right = p.trans(&t, &to);
        if !is_given {
            // And looking it up gives its number, since all are different.
            let back = p.inst(back, &[(0, V1), (1, list.clone())]);
            let table = p.inst(&table, &[(1, list.clone())]);
            let to_table = replace(&back.l, &table.r, &HOLE);
            let t = p.within(&to_table, &table);
            let back = p.trans(&t, &back);
            let back = p.within(&and(&all_parts, &and(&name_is_fine, &and(&HOLE, &yes()))), &back);
            let from = same_conditions(p, &is(&right), &back.l, &atoms);
            let to = same_conditions(p, &back.r, &is(&name_is_fine), &atoms);
            let t = p.trans(&from, &back);
            let t = p.trans(&t, &to);
            is_right = p.trans(&t, &is_right);
        }
        // In terms of the function that says it of all lists.
        let condition = and(&fine, &known_here);
        let with = |t: &Term| and(&and(&HOLE, &known_here), &and(t, &yes()));
        let from = p.within(&with(&right), &is_parts);
        let between = same_conditions(p, &from.r, &is_right.l, &atoms);
        let t = p.trans(&from, &between);
        let t = p.trans(&t, &is_right);
        let to = p.within(&with(&yes()), &is_parts);
        let between = same_conditions(p, &t.r, &to.r, &atoms);
        let t = p.trans(&t, &between);
        let to = p.sym(&to);
        let is_right = p.trans(&t, &to);

        // So the fact about the name holds without that condition.
        let name = p.inst(name, &[(0, item.clone()), (3, tables_for(s, &x))]);
        let name = p.simplify(&name);
        let name = under_more(p, &name);
        let rest = |t: &Term| {
            // After its own conditions, one or two.
            let mut t = t.clone();
            for _ in 0..if is_given { 1 } else { 2 } {
                let Tail::Call(_, _, rest) = &t.tail else { unreachable!() };
                t = rest.as_ref().clone();
            }
            t
        };
        let mut without = |t: &Term| {
            let (a, b) = (and(&right, &yes()), and(&yes(), &yes()));
            inside_if(p, OR, &condition, &a, &b, &is_right, &and(&HOLE, &rest(t)))
        };
        let (from, to) = (without(&name.l), without(&name.r));
        let from = p.sym(&from);
        let name = p.within(&and(&condition, &HOLE), &name);
        let between = p.prove(&from.r, &name.l, &[]);
        let t = p.trans(&from, &between);
        let t = p.trans(&t, &name);
        let between = p.prove(&t.r, &to.l, &[]);
        let t = p.trans(&t, &between);
        let t = p.trans(&t, &to);
        let t = p.simplify(&t);
        if is_given {
            for keyword in ["define ", "rewrite ", "induct "] {
                let keyword = lit(&bytes(keyword.as_bytes()), &E);
                let t = p.within(&call(s.then, &HOLE, &keyword), &t);
                all.push(p.simplify(&t));
            }
        } else {
            all.push(t);
        }
    }
    all
}

/// For what the printer has on top of its stack: the state of `put_in`, that of `take_out`, and
/// the mark that this still holds back until it has all of the number.
const AT: &[(&str, &str, &str, Option<u8>)] = &[
    ("Cmd", TEXT, AT_WORD, None), ("Cmd0", TEXT, AT_WORD, None), ("Cmd1", TEXT, AT_WORD, None),
    ("Term", TEXT, AT_WORD, None), ("Term0", TEXT, AT_WORD, None), ("Term1", TEXT, AT_WORD, None),
    ("Bit", TEXT, AT_WORD, None), ("Paren", TEXT, AT_WORD, None),
    ("Rest", TEXT, BITS, None), ("Rest0", TEXT, BITS, None), ("Rest1", TEXT, BITS, None),
    ("RestBit", TEXT, BITS, None), ("RestParen", TEXT, BITS, None),
    ("VarM", "100", DIGITS, Some(marks::NUMBER)), ("VarD", "100", DIGITS, Some(marks::NUMBER)),
    ("CallM", "001", AT_WORD, Some(marks::CALL)), ("CallD", "001", AT_WORD, Some(marks::CALL)),
    ("EqnM", "010", AT_WORD, Some(marks::EQUATION)), ("EqnD", "010", AT_WORD, Some(marks::EQUATION)),
    ("ThmM", "011", AT_WORD, Some(marks::THEOREM)), ("ThmD", "011", AT_WORD, Some(marks::THEOREM)),
    ("Fact", TEXT, AT_WORD, None), ("Eqn", TEXT, AT_WORD, None),
    ("Case", TEXT, OTHER, None), ("Case1", TEXT, OTHER, None),
    ("PathS", TEXT, AT_WORD, None), ("PathS0", TEXT, AT_WORD, None), ("PathS1", TEXT, AT_WORD, None),
    ("Path", TEXT, OTHER, None), ("Path0", TEXT, OTHER, None), ("Path1", TEXT, OTHER, None),
    ("How", TEXT, AT_WORD, None),
];
const TEXT: &str = "000";

/// Taking out what was put in, over a whole text that the printer writes.
fn whole_text(p: &mut Prover, s: Strings) {
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    // The state of the induction starts with what is on top of the printer's stack. Then come
    // the number so far, the last bit first, how many names were given, the rest of the stack,
    // and the lists, which stay the same.
    let four = |z: &Term, given: &Term, rest: &Term, lists: &Term| {
        s.pair(z, &s.pair(given, &s.pair(rest, lists)))
    };
    let rows = |f: &dyn Fn(&str, Option<&(&str, &str, &str, Option<u8>)>) -> Term| -> Vec<_> {
        (0..1 << WIDTH).map(|n| format!("{n:0WIDTH$b}")).map(|key| {
            let at = AT.iter().find(|(at, ..)| code(PRINTER, at) == key);
            let t = f(&key, at);
            (key, t)
        }).collect()
    };
    let (z, given) = (part(&V0), part(&after(&V0)));
    let (rest, lists) = (part(&after(&after(&V0))), after(&after(&after(&V0))));
    let nothing = |t: &Term| subst(t, &[(0, E)]);
    let table = |p: &mut Prover, f: &dyn Fn(&str, Option<&(&str, &str, &str, Option<u8>)>) -> Term| {
        let f = p.table(&rows(f), &nothing(&f(MISTAKE, None)));
        one(f, &V1)
    };
    let q = table(p, &|key, _| lit(key, &rest));
    let count = table(p, &|_, _| given.clone());
    let all_lists = table(p, &|_, _| lists.clone());
    let put_state = table(p, &|_, at| match at {
        Some((_, state, _, Some(_))) => lit(&format!("{FIRST_BIT}{state}"), &s.pair(&z, &E)),
        _ => lit(&format!("{FIRST_BIT}{TEXT}0"), &E),
    });
    let take_state = table(p, &|_, at| {
        lit(&format!("{FIRST_BIT}{}0", at.map_or(AT_WORD, |(_, _, state, _)| state)), &E)
    });
    let held = table(p, &|_, at| match at {
        Some((.., Some(mark))) => lit(&bytes(&[*mark]), &one(MARKS_OF_NUMBER, &call(REVAPP, &z, &E))),
        _ => E,
    });
    let put_in = |text: &Term, q: &Term| call(MARKS_PUT_IN, text, q);
    let take_out = |text: &Term, q: &Term| call(MARKS_TAKE_OUT, text, q);
    let missing = |text: &Term, q: &Term| call(MARKS_MISSING, text, q);
    let state = |state: &str, rest: &Term| lit(&format!("{FIRST_BIT}{state}0"), rest);

    // The `)` after a word stay as they are.
    for (go, start, copies) in [
        (MARKS_PUT_IN, TEXT, true), (MARKS_TAKE_OUT, AT_WORD, true), (MARKS_MISSING, TEXT, false),
    ] {
        let end = |t: &Term, q: &Term| call(go, t, &state(start, q));
        // v1 is the text after them, and then the names.
        let (text, q) = (part(&V1), after(&V1));
        let f = p.define(|f| {
            let more = call(f, &V0, &V1);
            [end(&text, &q), end(&text, &q), if copies { lit(&bytes(b") "), &more) } else { more }]
        });
        let l = end(&app(&one(CLOSE, &V0), &V1), &V2);
        let r = end(&V1, &V2);
        let r = if copies { app(&one(CLOSE, &V0), &r) } else { r };
        p.both_rule(f, &s.pair(&V1, &V2), &l, &r, &[]);
    }
    // Marks for the bits of a number that has one more.
    for b in ["0", "1"] {
        let mark = lit(&bytes(&[if b == "0" { marks::BIT_0 } else { marks::BIT_1 }]), &E);
        let f = p.define(|f| {
            let more = |c: u8| lit(&bytes(&[c]), &call(f, &V0, &V1));
            [mark.clone(), more(marks::BIT_0), more(marks::BIT_1)]
        });
        let l = one(MARKS_OF_NUMBER, &app(&V0, &lit(b, &E)));
        p.both_rule(f, &V1, &l, &app(&one(MARKS_OF_NUMBER, &V0), &mark), &[]);
    }

    // What was below something on the printer's stack is on top then. It isn't known what that
    // is, but it's something that waits, so all states are those for the start of a word.
    let whole = |f: &dyn Fn(&str) -> Term| -> Vec<_> {
        (0..1 << WIDTH).map(|n| format!("{n:0WIDTH$b}")).map(|key| { let t = f(&key); (key, t) }).collect()
    };
    let head = p.table(&whole(&|key| lit(key, &E)), &E);
    let below = p.table(&whole(&|_| V0), &E);
    for f in [WAITING, AT_COMMAND] {
        let top = one(f, &V0);
        let new = app(&one(head, &top), &four(&E, &V1, &one(below, &top), &V2));
        for (part, is) in [
            (&q, top.clone()), (&count, V1), (&all_lists, V2), (&put_state, state(TEXT, &E)),
            (&take_state, state(AT_WORD, &E)), (&held, E),
        ] {
            let new = p.simp(&subst(part, &[(1, new.clone())])).r.as_ref().clone();
            p.prove_rule(&new, &is, &[(0, 7)]);
        }
    }
    // After a mistake, nothing comes any more.
    let nothing = p.define(|f| [E, call(f, &V0, &V1), call(f, &V0, &V1)]);
    for f in [NAMED_RUN, RUN_ENDS] {
        p.both_rule(nothing, &E, &call(f, &V0, &lit(MISTAKE, &E)), &E, &[]);
    }
    // For each step: what has to be right, what comes out, and the next state.
    let number = call(REVAPP, &z, &E);
    let of = lists_in(&lists);
    let used = |list: &Term| and(&one(PLAIN_NUMBER, &number), &call(LIST_ITEM, &number, list));
    let has_name = call(LIST_ITEM, &given, &of.all);
    let (mut right, mut out, mut next) = (Vec::new(), Vec::new(), Vec::new());
    for (at, _, _, held_back) in AT {
        for b in ["0", "1"] {
            let key = format!("{b}{}", code(PRINTER, at));
            // What the printer does, with the rest of its stack as v3.
            let now = lit(&key, &V3);
            let [say, then] = [RUN_SAY, RUN_NEXT].map(|f| p.simp(&one(f, &now)).r.as_ref().clone());
            let with_rest = |t: &Term| subst(t, &[(3, rest.clone())]);
            let gives = matches!((*at, b), ("Cmd0", _) | ("Cmd1", "0"));
            let ends = at.ends_with('M') && b == "0";
            right.push((key.clone(), match (*at, ends) {
                ("VarM", true) => one(PLAIN_NUMBER, &number),
                ("CallM" | "EqnM", true) => used(&of.functions),
                ("ThmM", true) => used(&of.theorems),
                _ if gives => has_name.clone(),
                _ => yes(),
            }));
            // A mark for a number is held back until that is complete, and then all of it comes.
            let held_now = held_back.map(|mark| {
                lit(&bytes(&[mark]), &one(MARKS_OF_NUMBER, &number))
            });
            let is_bit = at.ends_with('D');
            let starts = |t: &Term| t.bits.len() >= WIDTH && {
                let top: String = t.bits[..WIDTH].iter().map(|b| if *b { '1' } else { '0' }).collect();
                held_back.is_none() && AT.iter().any(|(at, .., mark)| mark.is_some() && code(PRINTER, at) == top)
            };
            out.push((key.clone(), match &held_now {
                Some(held) if ends => app(held, &with_rest(&say)),
                Some(_) => E,
                // The last thing that it says is the mark.
                None if starts(&then) => {
                    let all: String = say.bits.iter().map(|b| if *b { '1' } else { '0' }).collect();
                    lit(&all[..all.len() - 8], &E)
                }
                None => with_rest(&say),
            }));
            let number = if is_bit { lit(b, &z) } else if at.ends_with('M') && !ends { z.clone() } else { E };
            let count = if gives { one(SUCC, &given) } else { given.clone() };
            let (top, more) = if then.bits.len() >= WIDTH {
                let bits: String = then.bits.iter().map(|b| if *b { '1' } else { '0' }).collect();
                // After a mistake, nothing is left.
                let rest = if then.tail == E.tail { E } else { rest.clone() };
                let tail = lit(&bits[WIDTH..], &rest);
                (lit(&bits[..WIDTH], &E), tail)
            } else {
                (one(head, &with_rest(&then)), one(below, &with_rest(&then)))
            };
            next.push((key, app(&top, &four(&number, &count, &more, &lists))));
        }
    }
    let mistake = lit(MISTAKE, &four(&E, &E, &E, &E));
    let (right, out, next) = (p.table(&right, &yes()), p.table(&out, &E), p.table(&next, &mistake));
    let ends = |x: &Term| call(RUN_ENDS, x, &q);
    let fine = one(LISTS_ARE_FINE, &all_lists);
    // It doesn't matter if something is said twice.
    let later = |t: &Term| and(&V0, &and(&V1, t));
    p.prove_rule(&later(&and(&V0, &V2)), &later(&V2), &[(0, 1)]);
    p.prove_rule(&later(&and(&V2, &and(&V0, &V3))), &later(&and(&V2, &V3)), &[(0, 1)]);
    let f = p.define(|f| {
        let step = |b: &str| {
            let key = lit(b, &V1);
            let more = call(s.then, &call(f, &V0, &one(next, &key)), &one(out, &key));
            and(&fine, &and(&one(right, &key), &more))
        };
        [and(&fine, &and(&ends(&E), &tagged(&E))), step("0"), step("1")]
    });
    let text = call(NAMED_RUN, &V0, &q);
    let is_right = not(&missing(&text, &app(&put_state, &s.pair(&count, &all_lists))));
    let when = |t: &Term| and(&fine, &and(&is_right, &and(&ends(&V0), &tagged(t))));
    p.prove_rule(&and(&not(&not(&V0)), &V1), &and(&V0, &V1), &[(0, 1)]);
    p.prove_rule(&not(&app(&V0, &V1)), &and(&not(&V0), &not(&V1)), &[(0, 1)]);
    let l = when(&take_out(&put_in(&text, &app(&put_state, &s.pair(&count, &all_lists))), &app(&take_state, &tables_for(s, &all_lists))));
    let r = when(&app(&held, &text));
    let t = p.both(f, &V1, &l, &r, &[(1, 8)]);
    // At the start of a program, v0, whose lists are v1.
    let start = lit(&code(PRINTER, "Cmd"), &four(&E, &E, &lit("0", &E), &V1));
    let t = p.inst(&t, &[(1, start)]);
    let t = p.simplify(&t);
    p.qed(&t);
}

/// A term with another one in place of some part of it, wherever that is.
fn replace(t: &Term, part: &Term, by: &Term) -> Term {
    if t == part {
        return by.clone();
    }
    match &t.tail {
        Tail::Call(f, a, b) => {
            call(*f, &replace(a, part, by), &replace(b, part, by)).after(t.bits.iter().copied())
        }
        _ => t.clone(),
    }
}
