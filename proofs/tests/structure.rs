use bloop::{Command, Term, check_commands};
use bloop_named_text::functions::*;
use bloop_named_text::symbols::{PARSER, PRINTER, code};
use bloop_prove::*;

const AND: u32 = 0;

/// The last pass of `parse` undoes the first one of `print`, if a program ends properly.
#[test]
fn reading_undoes_writing() {
    let program = bloop_proofs::named_text::structure::prove();
    check_commands(program.clone()).unwrap();
    let stated: Vec<_> = program.iter().filter_map(|command| match command {
        Command::Qed(_, l, r) => Some((show(l), show(r))),
        _ => None,
    }).collect();
    // Both start with a command on their stack. The parser has 8 bits for characters before it.
    let start = |symbols, before: &str| lit(&format!("{before}{}0", code(symbols, "Cmd")), &E);
    let (printer, parser) = (start(PRINTER, ""), start(PARSER, "11111110"));
    let when = |t: &Term| call(AND, &call(RUN_ENDS, &V0, &printer), &lit("1", t));
    let read = call(NAMED_READ, &call(NAMED_RUN, &V0, &printer), &parser);
    assert_eq!(stated, [(show(&when(&V0)), show(&when(&read)))]);
}
