//! Lists that can be asked for item number n, and tables that have the number for an item.
//! `proofs/src/named_text/list.rs` proves that these give the same as the simple ways to do it.
//!
//! An item is made of groups of 8 bits. Each starts with a 1 and has 7 bits of the item, and
//! 8 zeros end the item.

use crate::decimal::*;
use crate::define::*;
use crate::helpers::*;
use bloop::Term;

/// The functions of the library that others use.
pub struct Lists {
    /// The 7 bits of each group of the first item.
    pub first: u32,
    rest: u32,
    item: u32,
    table_for: u32,
    look_up: u32,
    /// A bit for each item.
    pub each: u32,
    /// Whether a number has no zeros at its end.
    pub plain: u32,
    /// Whether looking up each item gives its own number, so that all are different.
    pub all_different: u32,
}

impl Lists {
    pub fn first(&self, list: Term) -> Term {
        one(self.first, list)
    }

    /// The list without its first item.
    pub fn rest(&self, list: Term) -> Term {
        call(self.rest, list, lit("0000", E))
    }

    pub fn item(&self, n: Term, list: Term) -> Term {
        call(self.item, n, list)
    }

    /// What `look_up` needs for a list.
    pub fn table(&self, list: Term) -> Term {
        one(self.table_for, list)
    }

    /// The number of an item, after a 1, or nothing.
    pub fn look_up(&self, item: Term, table: Term) -> Term {
        call(self.look_up, item, table)
    }
}

pub fn generate(d: &mut Defs) -> (Lists, Vec<(&'static str, u32)>) {
    // Every other item. The state: if this one is kept, if its end is read, and how many bits of
    // the group were read.
    let code = |keep: bool, end: bool, read: usize| format!("{}{}{read:03b}", u8::from(keep), u8::from(end));
    let states = || (0..32).map(|n| (n & 16 != 0, n & 8 != 0, n & 7));
    let row = |key: &str| -> (String, String) {
        let (keep, end, read) = states().find(|&(k, e, r)| code(k, e, r) == key[1..]).unwrap();
        let out = if keep { key[..1].to_string() } else { String::new() };
        let end = if read == 0 { &key[..1] == "0" } else { end };
        let next = if read < 7 { code(keep, end, read + 1) } else { code(keep != end, false, 0) };
        (out, next)
    };
    let out = d.table(6, E, |key| lit(&row(key).0, E));
    let next = d.table(6, E, |key| lit(&row(key).1, E));
    let half = d.define_rec(|n| {
        let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
        [E, go("0"), go("1")]
    });
    // The 7 bits of each group of the first item.
    let first = d.define_rec(|n| {
        let left = || or(and(V1, one(TAIL, V1)), and(not(V1), lit("1111111", E)));
        [E, and(V1, lit("0", call(n, V0, one(TAIL, V1)))), append(and(V1, lit("1", E)), call(n, V0, left()))]
    });
    // Item number n of a list.
    let item = d.define_rec(|n| {
        let go = |keep| call(n, V0, call(half, V1, lit(&code(keep, false, 0), E)));
        [one(first, V1), go(true), go(false)]
    });
    // The simple way, for people: without the first item, as many times as x has bits.
    //
    // The state says if the end of the item is read, and how many bits of the group were.
    let code = |end: bool, read: usize| format!("{}{read:03b}", u8::from(end));
    let next = d.table(5, E, |key| {
        let (end, read) = (0..16).map(|n| (n & 8 != 0, n & 7)).find(|&(e, r)| code(e, r) == key[1..]).unwrap();
        let end = if read == 0 { &key[..1] == "0" } else { end };
        // Nothing is next after the last bit.
        if end && read == 7 { E } else { lit(&code(end, (read + 1) % 8), E) }
    });
    let rest = d.define_rec(|n| {
        let go = |b| {
            let next = || one(next, lit(b, V1));
            or(and(not(next()), V0), and(next(), call(n, V0, next())))
        };
        [E, go("0"), go("1")]
    });
    let nth = d.define_rec(|n| {
        let go = || call(n, V0, call(rest, V1, lit(&code(false, 0), E)));
        [one(first, V1), go(), go()]
    });
    // As many ones as a number says.
    let double = d.define_rec(|n| [E, lit("11", one(n, V0)), lit("11", one(n, V0))]);
    // Whether a number has no zeros at its end. Then counting to it gives that number.
    let plain = d.define_rec(|n| [lit("1", E), and(V0, one(n, V0)), one(n, V0)]);
    let count = d.define_rec(|n| [E, one(double, one(n, V0)), lit("1", one(double, one(n, V0)))]);
    // A bit for each item, at its start. The state also says if this is after that.
    let state = |later: bool, end: bool, read: usize| format!("{}{}", u8::from(later), code(end, read));
    let start = d.table(6, E, |key| if &key[1..] == state(false, false, 0) { lit("1", E) } else { E });
    let next_at = d.table(6, E, |key| {
        let n = usize::from_str_radix(&key[2..], 2).unwrap();
        let (end, read) = (if n % 8 == 0 { &key[..1] == "0" } else { n >= 8 }, n % 8);
        // After the last bit of an item, the next one starts.
        let is_over = end && read == 7;
        lit(&state(!is_over, end && !is_over && read < 7, (read + 1) % 8), E)
    });
    let each = d.define_rec(|n| {
        let go = |b| append(one(start, lit(b, V1)), call(n, V0, one(next_at, lit(b, V1))));
        [E, go("0"), go("1")]
    });
    let each = d.unary(|x| call(each, x, lit(&state(false, false, 0), E)));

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
    // A table of the items: for each, a hash and its number, both as index codes.
    let hash = d.unary(|x| {
        let part = |k: usize| call(hashes[k], x.clone(), lit("0000", E));
        append(part(0), append(part(1), part(2)))
    });
    // This does one item for each bit of x. p has the next number as an index code, and then
    // the list.
    let (number, list) = (|| call(UNPAIR, V1, E), || after(V1));
    let build = d.define_rec(|n| {
        let go = || {
            let hashed = one(hash, call(item, number(), list()));
            pair(hashed, pair(number(), call(n, V0, pair(one(SUCC, number()), list()))))
        };
        [E, go(), go()]
    });
    let table = d.unary(|x| call(build, one(each, x.clone()), lit("0", x)));

    // The entries of a table whose hash starts with a bit, without that. If nothing is left of
    // a hash, that's fine as well. The state: where it is, and then the bit.
    //
    // It's at the start of an entry, or in the rest of its hash, or in its number, and keeps
    // that or not. In each, it's before a marker, or before the bit after that.
    let at = |place: &str| {
        let all = ["start", "hash", "number", "other hash", "other number"];
        let n = all.iter().position(|p| *p == place.trim_end_matches(" bit")).unwrap();
        format!("{n:03b}{}", u8::from(place.ends_with(" bit")))
    };
    let step = |key: &str| -> (String, String) {
        let (b, wanted) = (&key[..1], &key[5..]);
        let to = |place: &str| at(place) + wanted;
        let places = ["start", "hash", "number", "other hash", "other number"];
        let is = |p: &str| at(p) == key[1..5];
        let kept = |p: &str| !p.starts_with("other");
        for (i, place) in places.into_iter().enumerate() {
            let out = |bit: &str| if kept(place) { bit.to_string() } else { String::new() };
            if is(place) {
                return match (b, i) {
                    ("0", 0 | 1) => ("0".into(), to("number")),
                    ("0", 3) => (String::new(), to("other number")),
                    ("0", _) => (out("0"), to("start")),
                    (_, 0) => (String::new(), to("start bit")),
                    _ => (out("1"), to(&format!("{place} bit"))),
                };
            }
            if is(&format!("{place} bit")) {
                return if i > 0 {
                    (out(b), to(place))
                } else {
                    (String::new(), to(if b == wanted { "hash" } else { "other hash" }))
                };
            }
        }
        (String::new(), String::new())
    };
    let out = d.table(6, E, |key| lit(&step(key).0, E));
    let next = d.table(6, E, |key| lit(&step(key).1, E));
    let narrow = d.define_rec(|n| {
        let go = |b| append(one(out, lit(b, V1)), call(n, V0, one(next, lit(b, V1))));
        [E, go("0"), go("1")]
    });
    // That for each bit of a hash.
    let mut narrowed = d.define(V1, V1, V1);
    for _ in 0..12 {
        let after = narrowed;
        let go = |b: &str| call(after, V0, call(narrow, V1, lit(&(at("start") + b), E)));
        let (go0, go1) = (go("0"), go("1"));
        narrowed = d.define(V1, go0, go1);
    }
    // The number of the first entry whose item is the right one, after a 1. p has where this
    // is, the name as an index code, and the list. It's at the start of an entry (0), or before
    // a marker or bit of the rest of the hash (100, 101) or of the number (110, 111).
    let pick = d.define_rec(|n| {
        let data = || one(TAIL, V1);
        let (name, list) = (|| call(UNPAIR, data(), E), || after(data()));
        let go = |b: &str| {
            let number = || call(UNPAIR, after(lit(b, V0)), E);
            let is_it = || call(EQUAL, call(item, number(), list()), name());
            let start = |t: Term| and(one(STARTS0, V1), t);
            // Where it goes on, from the start and from inside.
            let from_start = lit(if b == "0" { "110" } else { "101" }, data());
            let (in_number, at_bit) = (|| one(STARTS1, data()), || one(STARTS1, one(TAIL, data())));
            let rest = || one(TAIL, one(TAIL, data()));
            let marker = if b == "1" {
                or(and(in_number(), lit("111", rest())), and(not(in_number()), lit("101", rest())))
            } else {
                or(and(in_number(), lit("0", rest())), and(not(in_number()), lit("110", rest())))
            };
            let bit = or(and(in_number(), lit("110", rest())), and(not(in_number()), lit("100", rest())));
            let inside = or(and(at_bit(), bit), and(not(at_bit()), marker));
            let state = or(and(one(STARTS0, V1), from_start), and(one(STARTS1, V1), inside));
            let found = start(and(is_it(), lit("1", number())));
            or(found, call(n, V0, state))
        };
        [E, go("0"), go("1")]
    });
    // The number of a name in a table, after a 1. p has the table as an index code, and then
    // the list.
    let look_up = d.unary_with(|x, p| {
        let candidates = call(narrowed, one(hash, x.clone()), call(UNPAIR, p.clone(), E));
        call(pick, candidates, lit("0", pair(x, after(p))))
    });
    // And the simple way, for people: the first number whose item is the name. This tries one
    // for each bit of x. p has the next number, and then the name, both as index codes, and
    // then the list.
    let index = d.define_rec(|n| {
        let go = || {
            let (name, list) = (|| call(UNPAIR, after(V1), E), || after(after(V1)));
            let is_it = || call(EQUAL, call(item, number(), list()), name());
            let more = call(n, V0, pair(one(SUCC, number()), pair(name(), list())));
            or(and(is_it(), lit("1", number())), more)
        };
        [E, go(), go()]
    });
    // Whether each item is found with its own number, with a table that is made once. x has a bit for
    // each. p has the next number, and then the table, both as index codes, and then the list.
    let try_from = d.define_rec(|n| {
        let go = || {
            let both = || after(V1);
            let name = call(item, number(), after(both()));
            let found = call(look_up, name, both());
            and(call(EQUAL, found, lit("1", number())), call(n, V0, pair(one(SUCC, number()), both())))
        };
        [lit("1", E), go(), go()]
    });
    let try_all = d.unary(|x| {
        let both = pair(one(table, x.clone()), x.clone());
        call(try_from, one(each, x), lit("0", both))
    });
    let table_for = d.unary(|x| pair(one(table, x.clone()), x));
    let lists = Lists { first, rest, item, table_for, look_up, each, plain, all_different: try_all };
    let functions = vec![
        ("LIST_HALF", half), ("LIST_FIRST", first), ("LIST_ITEM", item), ("LIST_REST", rest),
        ("LIST_NTH", nth), ("DOUBLE", double), ("COUNT", count), ("PLAIN_NUMBER", plain), ("LIST_EACH", each),
        ("LIST_HASH", hash), ("LIST_BUILD", build), ("LIST_TABLE", table), ("LIST_TABLE_FOR", table_for), ("LIST_NARROW", narrow),
        ("LIST_NARROWED", narrowed), ("LIST_PICK", pick), ("LIST_LOOK_UP", look_up),
        ("LIST_INDEX", index), ("LIST_TRY_FROM", try_from), ("LIST_ALL_DIFFERENT", try_all),
    ];
    (lists, functions)
}
