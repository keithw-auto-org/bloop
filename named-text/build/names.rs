//! The names in a program, and default names.
//!
//! A program of named text is the list of names that it gives, in order, and then a Bloop
//! program. That has one more bit after the start of each call, which is 1 if the call has
//! parentheses.
//!
//! Each name is an item of a list as in `list.rs`: its characters, with 7 bits for each. The
//! first one is `f` for a function and `t` for a theorem. After the last name, there is `END`.

use crate::decimal::*;
use crate::define::*;
use crate::helpers::*;
use crate::list::Lists;
use bloop::Term;

/// What comes after the last name. No group of 8 bits in a name starts like this: a character
/// starts with a 1, and the end of a name is 8 zeros.
pub const END: &str = "01";

/// The 7 bits of a character.
pub fn seven(c: char) -> String {
    (0..7).map(|i| if c as u8 >> i & 1 == 1 { '1' } else { '0' }).collect()
}

pub struct Names {
    before_end: u32,
    after_end: u32,
    functions: u32,
    theorems: u32,
    spell: u32,
    default: u32,
    kinds: u32,
    good: u32,
    lists_are_fine: u32,
}

impl Names {
    /// The names of a program, and what follows them.
    pub fn names(&self, program: Term) -> Term {
        call(self.before_end, program, lit(START, E))
    }

    pub fn rest(&self, program: Term) -> Term {
        call(self.after_end, program, lit(START, E))
    }

    /// Those that are for functions, and those for theorems.
    pub fn of_functions(&self, names: Term) -> Term {
        one(self.functions, names)
    }

    pub fn of_theorems(&self, names: Term) -> Term {
        one(self.theorems, names)
    }

    /// The text of a name, with the dot after its first character.
    pub fn spell(&self, name: Term) -> Term {
        call(self.spell, name, lit("0", E))
    }

    /// Default names, for a string with a 0 for each function and a 1 for each theorem.
    pub fn default(&self, kinds: Term) -> Term {
        call(self.default, kinds, lit("00", E))
    }

    /// That string for some names.
    pub fn kinds(&self, names: Term) -> Term {
        call(self.kinds, names, lit(START, E))
    }

    /// Whether all lists are fine: that of all names, and then those of functions and theorems.
    /// Each name can be written, and those of functions are all different, and those of theorems.
    pub fn lists_are_fine(&self, lists: Term) -> Term {
        one(self.lists_are_fine, lists)
    }

    /// Whether these are names that can be written.
    pub fn good(&self, names: Term) -> Term {
        call(self.good, names, lit("00", E))
    }
}

/// Where a function is that goes over names: how much was read of a group of 8 bits, which has
/// a character, or is the end of a name, or `END`.
const PLACES: [&str; 15] = [
    "", "c1", "c2", "c3", "c4", "c5", "c6", "c7", "z1", "e2", "e3", "e4", "e5", "e6", "e7",
];
const START: &str = "00000";

fn place(bits: &str) -> Option<&'static str> {
    PLACES.get(usize::from_str_radix(bits, 2).unwrap()).copied()
}

fn code(place: &str) -> String {
    format!("{:05b}", PLACES.iter().position(|p| *p == place).unwrap())
}

/// The next place, or nothing after `END`.
fn next(place: &str, bit: &str) -> Option<String> {
    Some(match (place, bit) {
        ("", "1") => "c1".into(),
        ("", _) => "z1".into(),
        ("z1", "0") => "e2".into(),
        ("z1", _) => return None,
        ("c7" | "e7", _) => String::new(),
        _ => format!("{}{}", &place[..1], place[1..].parse::<u8>().unwrap() + 1),
    })
}

pub fn generate(d: &mut Defs, h: &Helpers, l: &Lists) -> (Names, Vec<(&'static str, u32)>) {
    // Up to `END`, and after it. The first one can only put out the 0 that the end of a name
    // starts with once it knows that it isn't `END`.
    let next_place = d.table(6, E, |key| {
        let after = place(&key[1..]).and_then(|p| next(p, &key[..1]));
        after.map_or(E, |p| lit(&code(&p), E))
    });
    let out = d.table(6, E, |key| match (place(&key[1..]), &key[..1]) {
        (Some("z1"), "0") => lit("00", E),
        (Some(""), "1") => lit("1", E),
        (Some(p), b) if p.starts_with(['c', 'e']) => lit(b, E),
        _ => E,
    });
    let before_end = d.define_rec(|n| {
        let go = |b| {
            let next = || one(next_place, lit(b, V1));
            append(one(out, lit(b, V1)), and(next(), call(n, V0, next())))
        };
        [E, go("0"), go("1")]
    });
    let after_end = d.define_rec(|n| {
        let go = |b| {
            let next = || one(next_place, lit(b, V1));
            or(and(not(next()), V0), and(next(), call(n, V0, next())))
        };
        [E, go("0"), go("1")]
    });

    // The names that start with an `f` or a `t`. The third bit of a name says which: it's the
    // second one of the first character. Then this puts out the first two again.
    //
    // The state is the place, and if the first character is over, and if this name is kept.
    let mut only = |second: &str| {
        let state = |place: &str, later: bool, kept: bool| {
            format!("{}{}{}", code(place), u8::from(later), u8::from(kept))
        };
        let step = |key: &str| -> Option<(String, String)> {
            let (b, at) = (&key[..1], place(&key[1..6])?);
            let (later, kept) = (&key[6..7] == "1", &key[7..] == "1");
            let after = next(at, b)?;
            Some(match (at, later) {
                // Nothing is known yet.
                ("", false) if b == "1" => (String::new(), state(&after, false, false)),
                ("c1", false) => (String::new(), state(&after, false, false)),
                ("c2", false) if b == second => (format!("10{b}"), state(&after, true, true)),
                ("c2", false) => (String::new(), state(&after, true, false)),
                _ => {
                    let is_over = at == "e7";
                    let out = if kept { b.to_string() } else { String::new() };
                    (out, state(&after, !is_over, kept && !is_over))
                }
            })
        };
        let out = d.table(8, E, |key| lit(&step(key).unwrap_or_default().0, E));
        let next = d.table(8, E, |key| lit(&step(key).unwrap_or_default().1, E));
        let only = d.define_rec(|n| {
            let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
            [E, go("0"), go("1")]
        });
        let start = state("", false, false);
        d.unary(|x| call(only, x, lit(&start, E)))
    };
    let (functions, theorems) = (only(&seven('f')[1..2]), only(&seven('t')[1..2]));

    // A name's text: 8 bits for each character, and a dot after the first one. p has a 0 before
    // the dot was written and a 1 after that, and a 1 for each bit that was read.
    let dot = ascii(".");
    let spell = d.define_rec(|n| {
        let go = |b: &str| {
            let is_last = || tails(5, one(TAIL, V1));
            let last = or(and(starts("0", V1), lit(&format!("0{dot}"), E)), lit("0", E));
            let more = append(or(and(starts("0", V1), lit("0", E)), lit("1", E)), lit("1", one(TAIL, V1)));
            lit(b, append(and(is_last(), last), call(n, V0, choose(is_last(), lit("1", E), more))))
        };
        [E, go("0"), go("1")]
    });

    // Default names: the first character, and the number as text. p has how many functions and
    // theorems there are so far, as a pair, whose second part is an index code, too.
    let sevens = d.define_rec(|n| {
        // p has a 1 for each bit that is left of 8.
        let go = |b: &str| {
            let kept = and(one(TAIL, V1), lit(b, E));
            append(kept, call(n, V0, or(one(TAIL, V1), lit("11111111", E))))
        };
        [E, go("0"), go("1")]
    });
    // And here, for each bit that is left of 7. If there aren't as many, zeros follow.
    let zeros = d.define_rec(|n| [E, lit("0", one(n, V0)), lit("0", one(n, V0))]);
    let grouped = d.define_rec(|n| {
        let go = |b: &str| {
            let out = or(and(V1, lit(b, E)), lit(&format!("1{b}"), E));
            let left = choose(V1, one(TAIL, V1), lit("111111", E));
            append(out, call(n, V0, left))
        };
        [one(zeros, V1), go("0"), go("1")]
    });
    let name = |c: char, n: Term| {
        let digits = call(sevens, one(DECIMAL, n), lit("11111111", E));
        append(call(grouped, lit(&seven(c), digits), E), lit("00000000", E))
    };
    let default = d.define_rec(|n| {
        let (f, t) = (|| part(V1), || part(after(V1)));
        let both = |f, t| pair(f, pair(t, E));
        let go = |c, number, next| append(name(c, number), call(n, V0, next));
        [E, go('f', f(), both(one(SUCC, f()), t())), go('t', t(), both(f(), one(SUCC, t())))]
    });
    // The third bit of a name says what it is, as above. After the first character, the place
    // has nothing to do with that any more, so this only needs one bit more.
    let state = |place: &str, later: bool| format!("{}{}", code(place), u8::from(later));
    let step = |key: &str| -> Option<(String, String)> {
        let (b, at, later) = (&key[..1], place(&key[1..6])?, &key[6..] == "1");
        let after = next(at, b)?;
        let is_new = at == "c2" && !later;
        let out = if !is_new { "" } else if *b == seven('f')[1..2] { "0" } else { "1" };
        Some((out.into(), state(&after, (later || is_new) && at != "e7")))
    };
    let out = d.table(7, E, |key| lit(&step(key).unwrap_or_default().0, E));
    let next = d.table(7, E, |key| lit(&step(key).unwrap_or_default().1, E));
    let kinds = d.define_rec(|n| {
        let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
        [E, go("0"), go("1")]
    });
    let kinds = {
        let start = state("", false);
        d.define(E, call(kinds, lit("0", V0), lit(&start, E)), call(kinds, lit("1", V0), lit(&start, E)))
    };

    // Whether these are names, each with a kind and one or more characters that a name can
    // have. The state: how many characters there were, up to two, and then a 1 for each bit
    // that is left of a group.
    let kind = d.table(7, E, |key| if key == seven('f') || key == seven('t') { lit("1", E) } else { E });
    let allowed = d.table(7, E, |key| {
        let byte = (0..7).fold(0u8, |n, i| n | u8::from(key.as_bytes()[i] == b'1') << i);
        if byte.is_ascii_graphic() && !b"()#@".contains(&byte) { lit("1", E) } else { E }
    });
    // Whether all characters of some text are allowed, with 7 bits for each. The state: a 1 for
    // each bit of a character that comes before the last one, a 0, and the bits that were
    // read, the last one first.
    let is_character = d.table(7, E, |key| {
        let character: String = key.chars().rev().collect();
        and(not(V0), one(allowed, lit(&character, E)))
    });
    let at_start = d.table(8, E, |key| if key == FIRST_BIT { lit("1", E) } else { E });
    let characters = d.define_rec(|n| {
        let go = |b: &str| {
            // Whether this is the last bit of a character. If not, it comes after the first 0.
            let is_last = || and(starts("1", V1), starts("0", one(TAIL, V1)));
            let ok = or(not(is_last()), one(is_character, lit(b, tails(2, V1))));
            let next = choose(is_last(), lit(FIRST_BIT, E), call(h.insert, one(TAIL, V1), lit(b, E)));
            and(ok, call(n, V0, next))
        };
        [one(at_start, V1), go("0"), go("1")]
    });
    let fine = ["f", "t", "ft"].map(|kinds| {
        let rest = and(V0, call(characters, V0, lit(FIRST_BIT, E)));
        d.table(7, E, |key| if kinds.chars().any(|c| key == seven(c)) { rest.clone() } else { E })
    });
    // Whether all items of a list are. This looks at one for each bit of x.
    let all_fine = fine.map(|fine| {
        let all = d.define_rec(|n| {
            let go = || and(one(fine, l.first(V1)), call(n, V0, l.rest(V1)));
            [lit("1", E), go(), go()]
        });
        d.unary(|x| call(all, one(l.each, x.clone()), x))
    });
    let lists_are_fine = d.unary(|x| {
        let (functions, theorems) = (|| part(after(x.clone())), || after(after(x.clone())));
        let different = |list| one(l.all_different, list);
        let fine = |k: usize, list| one(all_fine[k], list);
        let last = and(fine(1, theorems()), fine(2, part(x.clone())));
        and(different(functions()), and(different(theorems()), and(fine(0, functions()), last)))
    });
    let zeros = d.table(7, E, |key| if key == "0000000" { lit("1", E) } else { E });
    let good = d.define_rec(|n| {
        let left = || tails(2, V1);
        let first = || starts("0", V1);
        let second = || and(starts("1", V1), starts("0", one(TAIL, V1)));
        let third = || starts("1", one(TAIL, V1));
        let go = |b: &str| {
            let keep = |t: Term| append(or(and(first(), lit("00", E)), or(and(second(), lit("10", E)), lit("11", E))), t);
            let state = if b == "1" {
                let after = or(and(first(), lit("10", E)), lit("11", E));
                choose(left(), keep(one(TAIL, left())), append(after, lit("1111111", E)))
            } else {
                // The end of a name, whose bits don't matter for what comes next.
                choose(left(), keep(one(TAIL, left())), lit("001111111", E))
            };
            let ok = if b == "1" {
                or(and(first(), one(kind, V0)), and(not(first()), one(allowed, V0)))
            } else {
                and(third(), one(zeros, V0))
            };
            and(or(left(), ok), call(n, V0, state))
        };
        [first(), go("0"), go("1")]
    });
    let names = Names {
        before_end, after_end, functions, theorems, spell, default, kinds, good, lists_are_fine,
    };
    let functions = vec![
        ("NAMES_BEFORE_END", before_end), ("NAMES_AFTER_END", after_end),
        ("NAMES_OF_FUNCTIONS", functions), ("NAMES_OF_THEOREMS", theorems), ("NAMES_SPELL", spell),
        ("NAMES_GROUPED", grouped), ("NAMES_DEFAULT", default), ("NAMES_KINDS", kinds), ("NAMES_ALLOWED", allowed), ("NAMES_CHARACTERS", characters), ("NAMES_IS_CHARACTER", is_character),
        ("NAMES_ALL_FUNCTIONS", all_fine[0]), ("NAMES_ALL_THEOREMS", all_fine[1]),
        ("NAMES_ALL", all_fine[2]), ("NAMES_FINE_FUNCTION", fine[0]),
        ("NAMES_FINE_THEOREM", fine[1]), ("NAMES_FINE", fine[2]), ("LISTS_ARE_FINE", lists_are_fine), ("NAMES_GOOD", good),
    ];
    (names, functions)
}
