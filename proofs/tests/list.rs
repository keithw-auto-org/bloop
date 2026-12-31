use bloop::{Command, Term, check_commands};
use bloop_named_text::functions::*;
use bloop_prove::*;
use bloop_raw_text::functions::{APPEND, CODE, EQUAL};

const AND: u32 = 0;

/// What is proved about lists and tables, in words that don't need the proof.
#[test]
fn the_theorems() {
    let program = bloop_proofs::list::prove();
    check_commands(program.clone()).unwrap();
    let stated: Vec<_> = program.iter().filter_map(|command| match command {
        Command::Qed(_, l, r) => Some((show(l), show(r))),
        _ => None,
    }).collect();
    let pair = |a: &Term, b: &Term| call(APPEND, &one(CODE, a), &lit("0", b));
    let (x, list) = (V0, V1);
    // Item number x is the one that counting gives.
    let item = (call(LIST_ITEM, &x, &list), call(LIST_NTH, &one(COUNT, &x), &list));
    // Looking up x in the table of a list gives the first number whose item is x.
    let table = pair(&one(LIST_TABLE, &list), &list);
    let index = call(LIST_INDEX, &one(LIST_EACH, &list), &lit("0", &pair(&x, &list)));
    let look_up = (call(LIST_LOOK_UP, &x, &table), index);
    // If all items are different, and x is a number that has one, looking that up gives x.
    let when = |t: &Term| {
        let conditions = [one(LIST_ALL_DIFFERENT, &list), one(PLAIN_NUMBER, &x), item.0.clone()];
        conditions.iter().rfold(t.clone(), |t, condition| call(AND, condition, &t))
    };
    let found = call(LIST_LOOK_UP, &item.0, &pair(&one(LIST_TABLE, &list), &list));
    let found = call(EQUAL, &found, &lit("1", &x));
    let comes_back = (when(&found), when(&lit("1", &E)));
    // If all items are fine, item number x is, if there is one.
    let fine = |all: u32, fine: u32| {
        let when = |t: &Term| call(AND, &item.0, &call(AND, &one(all, &list), t));
        let yes = lit("1", &E);
        (when(&call(AND, &one(fine, &item.0), &yes)), when(&yes))
    };
    let functions = fine(NAMES_ALL_FUNCTIONS, NAMES_FINE_FUNCTION);
    let theorems = fine(NAMES_ALL_THEOREMS, NAMES_FINE_THEOREM);
    let either = fine(NAMES_ALL, NAMES_FINE);
    assert_eq!(stated, [item, look_up, comes_back, functions, theorems, either].map(|(l, r)| (show(&l), show(&r))));
}
