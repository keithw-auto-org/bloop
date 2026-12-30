//! Functions about a program's extra items and its names, and the helpers that all of
//! named text uses.
//!
//! A named program is a Bloop program with extra items in between. And where a function or
//! theorem is used, it has a name instead of a number.
//!
//! | Item | Bits |
//! | --- | --- |
//! | a bit of the Bloop program | `0`, then the bit |
//! | the start of a name | `1010`, then 1 if it's given here, then 1 if it's a theorem's |
//! | a character of a name | `100`, then its 8 bits |
//! | the end of a name | `1011` |
//! | `(` | `110` |
//! | `)` | `111` |

use crate::decimal::*;
use crate::define::*;
use crate::symbols::{WIDTH, code, symbol};
use bloop::Term;
use std::sync::OnceLock;

fn one(f: u32, x: Term) -> Term {
    call(f, x, E)
}

/// x without its first bits.
fn tails(count: usize, x: Term) -> Term {
    (0..count).fold(x, |x, _| one(TAIL, x))
}

/// The characters that mean something, somewhere. All others are treated alike.
const SPECIAL: &[u8] = b" \t\n#()@.0123456789evfdriqtSAB";
const KIND_WIDTH: usize = 5;
const _: () = assert!(SPECIAL.len() < 1 << KIND_WIDTH);

/// The item for a bit of a program, before some others.
pub fn bits(bits: &str, rest: Term) -> Term {
    lit(&bits.chars().map(|b| format!("0{b}")).collect::<String>(), rest)
}

/// What a function that goes over characters has before its state, at the start of one.
pub const FIRST_BIT: &str = "11111110";

/// What a name starts with: an `f` or a `t`.
pub const FUNCTION: &str = "01100110";
pub const THEOREM: &str = "00101110";

/// How many times `filter` is used to look up a name, each time for 2 bits of its hash.
const PAIRS: usize = 6;

pub const END_OF_NAME: &str = "1011";
pub const GIVEN_FUNCTION: &str = "101010";
pub const GIVEN_THEOREM: &str = "101011";
pub const USED_FUNCTION: &str = "101000";
pub const USED_THEOREM: &str = "101001";
pub const OPEN: &str = "110";
pub const CLOSE: &str = "111";

static OR: OnceLock<u32> = OnceLock::new();

/// x, unless it's empty, and otherwise y. This is for a choice, where one of the two is
/// empty. `append` would do too, but it goes over all of x, which can be long.
pub fn or(x: Term, y: Term) -> Term {
    call(*OR.get().expect("it's defined first"), x, y)
}

static AFTER_CODE: OnceLock<u32> = OnceLock::new();

/// What comes after the index code that x starts with. Raw text has a function for this as
/// well, but it goes over all of that.
pub fn after_code(x: Term) -> Term {
    call(*AFTER_CODE.get().expect("it's defined first"), x, E)
}

pub struct Helpers {
    pub take: u32,
    pub insert: u32,
    /// Bits of text as items for its characters.
    pub characters: u32,
    pub look_up: u32,
    filter: u32,
    find: u32,
    entry: u32,
}

impl Helpers {
    pub fn define(d: &mut Defs) -> Helpers {
        OR.set(d.define(V1, lit("0", V0), lit("1", V0))).expect("this is done once");
        // p isn't empty after a 1, before the bit that it says there is.
        let of_code = d.define_rec(|n| {
            [E, or(and(not(V1), V0), and(V1, call(n, V0, E))), call(n, V0, not(V1))]
        });
        AFTER_CODE.set(of_code).expect("this is done once");
        // The first bits of x, as many as p has.
        let take = d.define_rec(|n| {
            let rest = || call(n, V0, one(TAIL, V1));
            [E, and(V1, lit("0", rest())), and(V1, lit("1", rest()))]
        });
        // x with p after its first 0.
        let insert = d.define_rec(|n| [E, lit("0", append(V1, V0)), lit("1", call(n, V0, V1))]);
        // A dictionary is a list of names with their numbers. An entry has three parts, all
        // in groups of 8 bits. First comes a hash of the name: three groups, each with a 1,
        // 4 bits of the hash, and 3 zeros. Then a group for each character: a 1 and its 7
        // bits, since names are ASCII. Then the number: a 0 and 7 bits, one or more times.
        //
        // To look a name up, `filter` goes over the dictionary and only keeps the entries that
        // have the first 2 bits of the name's hash. The next time, it takes the next 2, and so
        // on. Few entries are left then, and `find` compares their names.
        //
        // That is fast because the evaluator remembers calls. All names whose hashes start the
        // same way have their first steps in common.

        // The 7 bits of each character, for text that has 8 for each.
        let sevens = d.define_rec(|n| {
            // p has a 1 for each bit that is left of 8.
            let go = |b: &str| {
                let kept = and(one(TAIL, V1), lit(b, E));
                append(kept, call(n, V0, or(one(TAIL, V1), lit("11111111", E))))
            };
            [E, go("0"), go("1")]
        });
        // Bits in groups that start with this one, with zeros at the end of the last one.
        let mut grouped = |marker: &str| {
            let zeros = d.define_rec(|n| [E, lit("0", one(n, V0)), lit("0", one(n, V0))]);
            d.define_rec(|n| {
                let go = |b: &str| {
                    let out = or(and(V1, lit(b, E)), lit(&format!("{marker}{b}"), E));
                    let left = or(and(V1, one(TAIL, V1)), and(not(V1), lit("111111", E)));
                    append(out, call(n, V0, left))
                };
                [one(zeros, V1), go("0"), go("1")]
            })
        };
        let (in_ones, in_zeros) = (grouped("1"), grouped("0"));
        // The bits of the groups with such a marker that x starts with, and what is after them.
        let mut groups = |marker: &str| {
            // p has a 1 for each bit that is left of a group. Only a marker can come after that.
            let left = || or(and(V1, one(TAIL, V1)), and(not(V1), lit("1111111", E)));
            let bits = d.define_rec(|n| {
                let go = |b: &str| if b == marker {
                    append(and(V1, lit(b, E)), call(n, V0, left()))
                } else {
                    and(V1, lit(b, call(n, V0, one(TAIL, V1))))
                };
                [E, go("0"), go("1")]
            });
            let rest = d.define_rec(|n| {
                let go = |b: &str| if b == marker {
                    call(n, V0, left())
                } else {
                    or(and(not(V1), lit(b, V0)), and(V1, call(n, V0, one(TAIL, V1))))
                };
                [E, go("0"), go("1")]
            });
            (bits, rest)
        };
        let ((ones, after_ones), (zeros, after_zeros)) = (groups("1"), groups("0"));
        // x without zeros at its end. This puts a 0 before what is left, unless that's nothing.
        let zero_before = d.define(E, lit("00", V0), lit("01", V0));
        let trimmed = d.define_rec(|n| [E, one(zero_before, one(n, V0)), lit("1", one(n, V0))]);

        // The hash. Each of its three parts comes from a machine with 16 states, which takes
        // one of two permutations of them for each bit.
        let mut seed = 0x2545_f491_4f6c_dd1du64;
        let mut hashes = [0; 3];
        for hash in &mut hashes {
            let permutations = [(); 2].map(|_| {
                let mut states: Vec<usize> = (0..16).collect();
                for i in (1..16).rev() {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    states.swap(i, (seed >> 20) as usize % (i + 1));
                }
                states
            });
            let next = permutations.map(|states| {
                d.table(4, E, |s| lit(&format!("{:04b}", states[usize::from_str_radix(s, 2).unwrap()]), E))
            });
            *hash = d.define_rec(|n| [V1, call(n, V0, one(next[0], V1)), call(n, V0, one(next[1], V1))]);
        }
        let hash = |k: usize, x: Term| call(hashes[k], x, lit("0000", E));

        // `filter`: where it is in an entry. Before it knows whether to keep one, this has which
        // 2 bits of the hash it looks at, and how many bits of the entry it has read. After
        // that, it's in the rest of the hash, in the name, or in the number.
        #[derive(Clone, Copy, PartialEq)]
        enum At {
            Undecided { pair: usize, read: usize },
            Hash { keep: bool, read: usize },
            Name { keep: bool, read: usize },
            Number { keep: bool, read: usize },
        }
        // Where in an entry the first of 2 bits of the hash is.
        let first_bit = |pair: usize| 8 * (pair / 2) + 1 + 2 * (pair % 2);
        let mut all: Vec<At> = Vec::new();
        for pair in 0..PAIRS {
            all.extend((0..=first_bit(pair) + 1).map(|read| At::Undecided { pair, read }));
        }
        for keep in [false, true] {
            all.extend((2..24).map(|read| At::Hash { keep, read }));
            all.extend((0..8).map(|read| At::Name { keep, read }));
            all.extend((0..8).map(|read| At::Number { keep, read }));
        }
        const AT_WIDTH: usize = 8;
        let code = |at: At| format!("{:0AT_WIDTH$b}", all.iter().position(|a| *a == at).unwrap());
        // After its state, p has the one after the first bit of an entry, and then the 2 bits.
        let step = |key: &str| -> (String, Term) {
            let (b, n) = (&key[..1], usize::from_str_radix(&key[1..], 2).unwrap());
            let Some(&at) = all.get(n) else { return (String::new(), E) };
            let to = |at: At| lit(&code(at), V0);
            let out = |keep: bool| if keep { b.to_string() } else { String::new() };
            match at {
                At::Undecided { pair, read } if read < first_bit(pair) => {
                    (String::new(), to(At::Undecided { pair, read: read + 1 }))
                }
                At::Undecided { pair, read } => {
                    let second = read - first_bit(pair);
                    let is_it = || one(if b == "0" { STARTS0 } else { STARTS1 }, tails(AT_WIDTH + second, V0));
                    let next = if second == 0 {
                        At::Undecided { pair, read: read + 1 }
                    } else {
                        At::Hash { keep: true, read: read + 1 }
                    };
                    let other = At::Hash { keep: false, read: read + 1 };
                    let next = or(and(is_it(), to(next)), and(not(is_it()), to(other)));
                    (String::new(), next)
                }
                At::Hash { keep, read } if read < 23 => (out(keep), to(At::Hash { keep, read: read + 1 })),
                At::Hash { keep, .. } => (out(keep), to(At::Name { keep, read: 0 })),
                At::Name { keep, read: 0 } if b == "0" => (out(keep), to(At::Number { keep, read: 1 })),
                At::Name { keep, read } => (out(keep), to(At::Name { keep, read: (read + 1) % 8 })),
                // The next entry.
                At::Number { read: 0, .. } if b == "1" => {
                    (String::new(), append(call(take, V0, lit(&"1".repeat(AT_WIDTH), E)), V0))
                }
                At::Number { keep, read } => (out(keep), to(At::Number { keep, read: (read + 1) % 8 })),
            }
        };
        // What was read before it was decided to keep an entry isn't needed any more, but its
        // place is.
        let before = |key: &str| -> Term {
            let (b, n) = (&key[..1], usize::from_str_radix(&key[1..], 2).unwrap());
            match all.get(n) {
                Some(&At::Undecided { pair, read }) if read == first_bit(pair) + 1 => {
                    let is_it = one(if b == "0" { STARTS0 } else { STARTS1 }, tails(AT_WIDTH + 1, V0));
                    let blank: String = (0..=read).map(|i| if i % 8 == 0 { '1' } else { '0' }).collect();
                    and(is_it, lit(&blank, E))
                }
                _ => lit(&step(key).0, E),
            }
        };
        let out = d.table(1 + AT_WIDTH, E, before);
        let next = d.table(1 + AT_WIDTH, E, |key| step(key).1);
        let filter = d.define_rec(|n| {
            let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
            [E, go("0"), go("1")]
        });

        // The number of a name, after a 1. This does a whole entry for each bit of x, which has
        // more than enough of them. p has the name as an index code, and then the entries.
        let find = d.define_rec(|n| {
            let all = || {
                let (wanted, entry) = (|| call(UNPAIR, V1, E), || tails(24, after_code(V1)));
                let numbers = || one(after_ones, entry());
                let is_it = || call(EQUAL, one(ones, entry()), wanted());
                let found = and(is_it(), lit("1", one(trimmed, one(zeros, numbers()))));
                let more = append(one(CODE, wanted()), lit("0", one(after_zeros, numbers())));
                and(after_code(V1), or(found, call(n, V0, more)))
            };
            [E, all(), all()]
        });
        // The entries that are left after all steps. x has the bits of the hash that are left.
        let mut steps = d.define(V1, V1, V1);
        for pair in (0..PAIRS).rev() {
            let [first, second] = [0, 1].map(|read| code(At::Undecided { pair, read }));
            let after = steps;
            let go = |b: &str| {
                let two = lit(b, call(take, V0, lit("1", E)));
                call(after, one(TAIL, V0), call(filter, V1, lit(&format!("{first}{second}"), two)))
            };
            let bodies = [V1, go("0"), go("1")];
            let [base, step0, step1] = bodies;
            steps = d.define(base, step0, step1);
        }
        let look_up_sevens = d.define_rec(|_| {
            let go = |b: &str| {
                let name = || lit(b, V0);
                let hashed = append(hash(0, name()), append(hash(1, name()), hash(2, name())));
                let left = || call(steps, hashed.clone(), V1);
                call(find, left(), append(one(CODE, name()), lit("0", left())))
            };
            [E, go("0"), go("1")]
        });
        let look_up = d.define_rec(|_| {
            let go = |b: &str| call(look_up_sevens, call(sevens, lit(b, V0), lit("11111111", E)), V1);
            [E, go("0"), go("1")]
        });
        // The entry for a name, whose number is p.
        let entry = d.define_rec(|_| {
            let go = |b: &str| {
                let name = || call(sevens, lit(b, V0), lit("11111111", E));
                let hashed = |k: usize, rest| lit("1", append(hash(k, name()), lit("000", rest)));
                let number = or(one(in_zeros, V1), lit("00000000", E));
                hashed(0, hashed(1, hashed(2, append(one(in_ones, name()), number))))
            };
            [E, go("0"), go("1")]
        });
        let characters = d.define_rec(|n| {
            let step = |b: &str| {
                let first = or(and(not(V1), lit(&format!("100{b}"), E)), and(V1, lit(b, E)));
                let left = or(and(not(V1), lit("1111111", E)), and(V1, one(TAIL, V1)));
                append(first, call(n, V0, left))
            };
            [E, step("0"), step("1")]
        });
        Helpers { take, insert, look_up, filter, find, characters, entry }
    }

    /// A function that goes over a text by characters. `step` says what to put out for one
    /// and what is next, by the state, which has this width, and the character, if it's one
    /// of `SPECIAL`. In both, v0 is what p has after the state, and v1 the character. `end`
    /// is what to put out when the text ends.
    pub fn by_characters(
        &self, d: &mut Defs, width: usize, step: impl Fn(&str, Option<u8>) -> (Term, Term),
        end: impl Fn(&str) -> Term,
    ) -> u32 {
        // First, which of those it is, so that the tables don't have to have all characters.
        let kind = |c: Option<u8>| {
            let n = c.map_or(0, |c| 1 + SPECIAL.iter().position(|&s| s == c).unwrap());
            format!("{n:0KIND_WIDTH$b}")
        };
        // This puts that in place of the character, whose last bit comes first here.
        let kinds = d.table(8, E, |key| {
            let c = key.bytes().fold(0, |n, b| n << 1 | u8::from(b == b'1'));
            lit(&kind(SPECIAL.contains(&c).then_some(c)), V0)
        });
        let row = |key: &str| {
            let n = usize::from_str_radix(&key[..KIND_WIDTH], 2).unwrap();
            let c = if n == 0 { Some(None) } else { SPECIAL.get(n - 1).map(|&c| Some(c)) };
            c.map_or((E, E), |c| step(&key[KIND_WIDTH..], c))
        };
        let out = d.table_with(V1, KIND_WIDTH + width, E, |key| row(key).0);
        let next = d.table_with(V1, KIND_WIDTH + width, E, |key| row(key).1);
        let end = d.table(width, E, end);
        // p has a 1 for each bit that comes before the last one of a character, a 0, the
        // character's bits so far, the last one first, and then the state. This doesn't look
        // at any bit before its turn, so that the evaluator can go over many at once.
        d.define_rec(|n| {
            let go = |b: &str| {
                let last = || one(STARTS0, V1);
                let key = || lit(b, one(TAIL, V1));
                let character = || call(REVAPP, call(self.take, key(), lit(&"1".repeat(8), E)), E);
                let on = |f: u32| call(f, one(kinds, key()), character());
                let after = lit(FIRST_BIT, on(next));
                let more = call(self.insert, one(TAIL, V1), lit(b, E));
                let state = or(and(last(), after), and(one(STARTS1, V1), more));
                append(and(last(), on(out)), call(n, V0, state))
            };
            [one(end, tails(8, V1)), go("0"), go("1")]
        })
    }
}

/// For the functions that go over items: where one is. That's what was read of an item, or
/// how many of a character's bits are left.
const PLACES: [&str; 17] = [
    "", "0", "1", "10", "11", "101", "1010", "10100", "10101",
    "8", "7", "6", "5", "4", "3", "2", "1 left",
];

/// Where one is in a program. In a name, this also has the last two bits of its start: if
/// it's given there, and if it's a theorem's.
#[derive(Clone, Copy, PartialEq)]
struct Place {
    place: &'static str,
    name: Option<&'static str>,
}

const PLACE_WIDTH: usize = 7;

impl Place {
    const START: Place = Place { place: "", name: None };

    fn all() -> impl Iterator<Item = Place> {
        let names = [None, Some("00"), Some("01"), Some("10"), Some("11")];
        PLACES.into_iter().flat_map(move |place| names.map(|name| Place { place, name }))
    }

    fn code(self) -> String {
        format!("{:0PLACE_WIDTH$b}", Place::all().position(|p| p == self).unwrap())
    }

    fn next(self, bit: &str) -> Place {
        let to = |place| Place { place, ..self };
        let is_one = bit == "1";
        match self.place {
            "" => to(if is_one { "1" } else { "0" }),
            "1" => to(if is_one { "11" } else { "10" }),
            "10" => to(if is_one { "101" } else { "8" }),
            "101" if is_one => Place::START,
            "101" => to("1010"),
            "1010" => to(if is_one { "10101" } else { "10100" }),
            "10100" => Place { place: "", name: Some(if is_one { "01" } else { "00" }) },
            "10101" => Place { place: "", name: Some(if is_one { "11" } else { "10" }) },
            "0" | "11" | "1 left" => to(""),
            left => to(PLACES[1 + PLACES.iter().position(|p| *p == left).unwrap()]),
        }
    }

    fn is_in_character(self) -> bool {
        PLACES[9..].contains(&self.place)
    }

    /// Whether this bit says that a name ends.
    fn is_end(self, bit: &str) -> bool {
        self.place == "101" && bit == "1"
    }
}

/// A function that goes over a program's items. `out` says what to put out, and `data` what
/// becomes of what p has after the place, for each place and bit. In both, that is v0.
fn over_items(
    d: &mut Defs, out: impl Fn(Place, &str) -> Term, data: impl Fn(Place, &str) -> Term,
) -> u32 {
    let row = |key: &str, f: &dyn Fn(Place, &str) -> Term| {
        let place = Place::all().find(|p| p.code() == key[1..]);
        place.map_or(E, |place| f(place, &key[..1]))
    };
    let next = |place: Place, bit: &str| lit(&place.next(bit).code(), data(place, bit));
    let out = d.table(1 + PLACE_WIDTH, E, |key| row(key, &out));
    let next = d.table(1 + PLACE_WIDTH, E, |key| row(key, &next));
    d.define_rec(|n| {
        let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
        [E, go("0"), go("1")]
    })
}

/// Adds the functions for lowering and names, and gives the numbers of those that have
/// names.
pub fn generate(d: &mut Defs, h: &Helpers) -> Vec<(&'static str, u32)> {
    // names: the names that a program gives. Each has a bit that says if it's a theorem's,
    // and its text as an index code: each bit after a 1, and then a 0.
    let names_from = over_items(
        d,
        |at, bit| match at.name {
            Some("10" | "11") if at.is_in_character() => lit(&format!("1{bit}"), E),
            Some("10" | "11") if at.is_end(bit) => lit("0", E),
            _ if at.place == "10101" => lit(bit, E),
            _ => E,
        },
        |_, _| E,
    );
    let names = d.unary(|x| call(names_from, x, lit(&Place::START.code(), E)));

    // How many functions and theorems have names so far: the index code of the first
    // number, that of the second, and then anything. And the same after one more of either.
    let functions = |x: Term| call(UNPAIR, x, E);
    let theorems = |x: Term| call(UNPAIR, after_code(x), E);
    let both = |f, t, x: Term| {
        let rest = after_code(after_code(x));
        append(one(CODE, f), lit("0", append(one(CODE, t), lit("0", rest))))
    };
    let one_function = d.unary(|x| both(one(SUCC, functions(x.clone())), theorems(x.clone()), x));
    let one_theorem = d.unary(|x| both(functions(x.clone()), one(SUCC, theorems(x.clone())), x));

    // The dictionary for a list of names, which has their numbers. A key starts with the
    // kind.
    //
    // This does a whole name for each bit of x, which has more than enough of them. p has the
    // numbers above, and then what is left of the list.
    let dictionary = d.define_rec(|n| {
        let go = || {
            let list = || after_code(after_code(V1));
            let text = || call(UNPAIR, one(TAIL, list()), E);
            let is = |kind: &str| one(if kind == "0" { STARTS0 } else { STARTS1 }, list());
            let entry = |kind: &str, start: &str, number: Term| {
                and(is(kind), call(h.entry, lit(start, text()), number))
            };
            let numbers = |kind: &str, count: u32| {
                let after = one(count, V1);
                let theorems = append(one(CODE, theorems(after.clone())), lit("0", E));
                and(is(kind), append(one(CODE, functions(after)), lit("0", theorems)))
            };
            let entry = or(entry("0", FUNCTION, functions(V1)), entry("1", THEOREM, theorems(V1)));
            let numbers = or(numbers("0", one_function), numbers("1", one_theorem));
            let rest = after_code(one(TAIL, list()));
            and(list(), append(entry, call(n, V0, append(numbers, rest))))
        };
        [E, go(), go()]
    });
    let by_name = d.unary(|x| call(dictionary, x.clone(), lit("00", x)));

    // The next functions collect a name's text, and look it up at its end. For that, p has
    // the text so far as an index code, the last bit first, then maybe something else, and
    // then the dictionary.
    let text = || call(REVAPP, call(UNPAIR, V0, E), E);
    let found = |kind: &str, dictionary: Term| {
        let kind = if kind.ends_with('0') { FUNCTION } else { THEOREM };
        call(h.look_up, lit(kind, text()), dictionary)
    };
    let start = |d: &mut Defs, f: u32, more: &str| {
        let p = |x| lit(&format!("{}0{more}", Place::START.code()), one(by_name, one(names, x)));
        d.unary(|x| call(f, x.clone(), p(x)))
    };
    let collected = |at: Place, bit: &str, after: Term| match at.name {
        Some(_) if at.is_in_character() => lit(&format!("1{bit}"), V0),
        Some(_) if at.is_end(bit) => lit("0", after),
        _ => V0,
    };

    // lower: the bits of the Bloop program, with the number of each name that is used.
    let lower_from = over_items(
        d,
        |at, bit| match at.name {
            _ if at.place == "0" => lit(bit, E),
            Some(name @ ("00" | "01")) if at.is_end(bit) => {
                append(one(CODE, one(TAIL, found(name, after_code(V0)))), lit("0", E))
            }
            _ => E,
        },
        |at, bit| collected(at, bit, after_code(V0)),
    );
    let lower = start(d, lower_from, "");

    // canonicalize: the same program without parentheses, and with each name's number as its
    // name.
    let number = d.unary(|n| append(one(h.characters, one(DECIMAL, n)), lit(END_OF_NAME, E)));
    let canonical_from = over_items(
        d,
        |at, bit| match at.name {
            _ if at.place == "0" => lit(&format!("0{bit}"), E),
            _ if ["10100", "10101"].contains(&at.place) => lit(&format!("{}{bit}", at.place), E),
            Some(name) if at.is_end(bit) => one(number, one(TAIL, found(name, after_code(V0)))),
            _ => E,
        },
        |at, bit| collected(at, bit, after_code(V0)),
    );
    let canonicalize = start(d, canonical_from, "");

    // lift: a Bloop program with those names. This goes over it with a stack. What it does
    // for an index depends on what that is of: it keeps that of a variable, and makes a name
    // of others. Below the stack are the numbers of functions and theorems so far.
    let (given, used) = ([GIVEN_FUNCTION, GIVEN_THEOREM], [USED_FUNCTION, USED_THEOREM]);
    let step = |key: &str| -> (Term, Term) {
        let (b, at) = (&key[..1], symbol(LIFT, &key[1..]).unwrap_or(""));
        let stack = |names: &[&str]| names.iter().map(|n| code(LIFT, n)).collect::<String>();
        let to = |names: &[&str]| (bits(b, E), lit(&stack(names), V0));
        // A command that gives a name, and the numbers after that.
        let gives = |k: usize, first: &str, names: &[&str]| {
            let (n, count) = if k == 0 { (functions(V0), one_function) } else { (theorems(V0), one_theorem) };
            let after = lit(&format!("{first}{}", stack(names)), one(count, V0));
            (bits(b, lit(given[k], one(number, n))), after)
        };
        let index = |name: &str, names: &[&str]| (bits(b, E), lit(&format!("{}0{}", stack(&[name]), stack(names)), V0));
        match (at, b) {
            ("Cmd", _) => to(&[if b == "0" { "Cmd0" } else { "Cmd1" }]),
            ("Cmd0", "0") => gives(0, "", &["Term", "Term", "Term", "Cmd"]),
            ("Cmd0", _) => gives(1, "", &["Fact", "Path", "How", "Cmd"]),
            ("Cmd1", "0") => {
                let first = format!("{}0", stack(&["Fn"]));
                gives(1, &first, &["Term", "Term", "Fact", "Fact", "Fact", "Cmd"])
            }
            ("Cmd1", _) => to(&["Eqn", "Term", "Term", "Cmd"]),
            ("Term", _) => to(&[if b == "0" { "Term0" } else { "Term1" }]),
            ("Term0", "0") | ("Path0", "0") | ("Case", "0") | ("Bit", _) | ("Var", "0") | ("How", "1") => to(&[]),
            ("Term0", _) => to(&["Bit", "Term"]),
            ("Term1", "0") => to(&["Var"]),
            ("Term1", _) => index("Fn", &["Term", "Term"]),
            ("Var", _) => to(&["Bit", "Var"]),
            ("Fact", "0") => to(&["Term"]),
            ("Fact", _) | ("How", _) => to(&["Eqn"]),
            ("Eqn", "0") => index("Fn", &["Case"]),
            ("Eqn", _) => index("Thm", &[]),
            ("Case", _) => to(&["Bit"]),
            ("Path", "0") => to(&["Path0"]),
            ("Path", _) => to(&["Bit", "Path"]),
            ("Path0", _) => to(&["Path"]),
            // An index of a name, whose bits so far are below, the last one first.
            ("Fn" | "Thm", "0") => {
                let numeral = call(REVAPP, call(UNPAIR, V0, E), E);
                (lit(used[usize::from(at == "Thm")], one(number, numeral)), after_code(V0))
            }
            ("Fn" | "Thm", _) => (E, lit(&stack(&[&format!("{at} bit")]), V0)),
            ("Fn bit" | "Thm bit", _) => {
                (E, lit(&format!("{}1{b}", stack(&[at.strip_suffix(" bit").unwrap()])), V0))
            }
            _ => (E, E),
        }
    };
    let out = d.table(1 + WIDTH, E, |key| step(key).0);
    let next = d.table(1 + WIDTH, E, |key| step(key).1);
    let lift_from = d.define_rec(|n| {
        let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
        [E, go("0"), go("1")]
    });
    let lift = d.unary(|x| call(lift_from, x, lit(&format!("{}00", code(LIFT, "Cmd")), E)));

    // Whether some text is one or more characters that a name can have.
    let allowed = d.table(8, E, |key| {
        let byte = (0..8).fold(0, |n, i| n | u8::from(key.as_bytes()[i] == b'1') << i);
        if byte.is_ascii_graphic() && !b"()#@".contains(&byte) { lit("1", E) } else { E }
    });
    let all_allowed = d.define_rec(|n| {
        // p has a 1 for each bit that is left of a character.
        let step = |b: &str| {
            let is_allowed = one(allowed, lit(b, V0));
            let left = or(and(V1, one(TAIL, V1)), and(not(V1), lit("1111111", E)));
            and(or(V1, is_allowed), call(n, V0, left))
        };
        [lit("1", E), step("0"), step("1")]
    });
    // Something for each wrong name in a program: one that is used and not given, or one
    // that is given and not allowed, or isn't found with its own number, because there's
    // the same one before. Here, p also has the numbers so far, before the dictionary.
    let wrong_from = over_items(
        d,
        |at, bit| match at.name {
            Some(name) if at.is_end(bit) => {
                let numbers = after_code(V0);
                let found = found(name, after_code(after_code(numbers.clone())));
                let number = if name == "10" { functions(numbers) } else { theorems(numbers) };
                let ok = if name.starts_with('0') {
                    found
                } else {
                    let own = call(EQUAL, found, lit("1", number));
                    and(text(), and(one(all_allowed, text()), own))
                };
                one(NOT, ok)
            }
            _ => E,
        },
        |at, bit| {
            let after = match at.name {
                Some("10") => one(one_function, after_code(V0)),
                Some("11") => one(one_theorem, after_code(V0)),
                _ => after_code(V0),
            };
            collected(at, bit, after)
        },
    );
    let wrong = start(d, wrong_from, "00");
    let good = d.unary(|x| not(one(wrong, x)));

    vec![
        ("NAMED_LOWER", lower), ("NAMES", names), ("NAMED_CANONICALIZE", canonicalize),
        ("NAMED_LIFT", lift), ("GOOD_NAMES", good), ("BY_NAME", by_name),
        ("LOOK_UP", h.look_up), ("FILTER", h.filter), ("FIND", h.find),
        ("OR", *OR.get().unwrap()), ("AFTER_CODE", *AFTER_CODE.get().unwrap()),
    ]
}

/// What can be on the stack of `lift`.
const LIFT: &[&str] = &[
    "Cmd", "Cmd0", "Cmd1", "Term", "Term0", "Term1", "Bit", "Var", "Fact", "Eqn", "Case", "Path",
    "Path0", "How", "Fn", "Fn bit", "Thm", "Thm bit",
];
