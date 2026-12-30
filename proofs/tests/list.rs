use bloop::{Command, Term, check_commands};
use bloop_named_text::functions::*;
use bloop_prove::*;
use bloop_raw_text::functions::{APPEND, CODE};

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
    assert_eq!(stated, [item, look_up].map(|(l, r)| (show(&l), show(&r))));
}
