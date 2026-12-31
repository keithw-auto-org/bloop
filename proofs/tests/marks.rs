use bloop::{Command, Term, check_commands};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{PRINTER, code};
use bloop_prove::*;
use bloop_raw_text::functions::{APPEND, CODE};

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
    let (program, names, tables) = (V0, V1, V2);
    // What the first pass of `print` writes, with marks.
    let start = lit(&format!("{}0", code(PRINTER, "Cmd")), &E);
    let marked = call(NAMED_RUN, &program, &start);
    let both = call(APPEND, &one(CODE, &names), &lit("0", &tables));
    // A function that goes over text has 8 bits for the characters before its state.
    let wrong = call(MARKS_WRONG, &marked, &lit("111111100000", &both));
    let when = |t: &Term| {
        let ends = call(AND, &call(RUN_ENDS, &program, &start), &lit("1", t));
        call(AND, &one(NOT, &wrong), &ends)
    };
    let text = call(MARKS_PUT_IN, &marked, &lit("111111100000", &names));
    let taken_out = call(MARKS_TAKE_OUT, &text, &lit("1111111000000", &tables));
    assert_eq!(stated, [(show(&when(&taken_out)), show(&when(&marked)))]);
}
