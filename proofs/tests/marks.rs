use bloop::{Command, Term, check_commands};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{PRINTER, code};
use bloop_prove::*;
use bloop_raw_text::functions::{APPEND, CODE, UNPAIR};

const AND: u32 = 0;
const NOT: u32 = 54;

/// The first pass of `parse` undoes the second one of `print`, if a program ends properly and
/// nothing is wrong with its names and numbers.
#[test]
fn names_come_through() {
    let program = bloop_proofs::marks::prove();
    check_commands(program.clone()).unwrap();
    let stated: Vec<_> = program.iter().filter_map(|command| match command {
        Command::Qed(_, l, r) => Some((show(l), show(r))),
        _ => None,
    }).collect();
    let (program, lists) = (V0, V1);
    let pair = |a: &Term, b: &Term| call(APPEND, &one(CODE, a), &lit("0", b));
    let (part, after) = (|x: &Term| one(UNPAIR, x), |x: &Term| one(AFTER_CODE, x));
    // What the first pass of `print` writes, with marks.
    let start = lit(&format!("{}0", code(PRINTER, "Cmd")), &E);
    let marked = call(NAMED_RUN, &program, &start);
    // A function that goes over text has 8 bits for the characters before its state. Then come
    // two numbers, which are 0 at first, and the lists.
    let state = lit("1111111000000", &lists);
    let when = |t: &Term| {
        let ends = call(AND, &call(RUN_ENDS, &program, &start), &lit("1", t));
        let missing = call(MARKS_MISSING, &marked, &state);
        call(AND, &one(LISTS_ARE_FINE, &lists), &call(AND, &one(NOT, &missing), &ends))
    };
    let text = call(MARKS_PUT_IN, &marked, &state);
    let [functions, theorems] = [part(&after(&lists)), after(&after(&lists))].map(|list| one(LIST_TABLE_FOR, &list));
    let taken_out = call(MARKS_TAKE_OUT, &text, &lit("1111111000000", &pair(&functions, &theorems)));
    assert_eq!(stated, [(show(&when(&taken_out)), show(&when(&marked)))]);
}
