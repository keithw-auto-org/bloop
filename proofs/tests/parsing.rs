use bloop::{Command, Term, check_commands};
use bloop_named_text::LAYER;
use bloop_prove::*;

const AND: u32 = 0;

/// Two of the six equations of a layer, for named text.
#[test]
fn parsing_undoes_printing() {
    let program = bloop_proofs::named_text::parsing::prove();
    check_commands(program.clone()).unwrap();
    let stated: Vec<_> = program.iter().filter_map(|command| match command {
        Command::Qed(_, l, r) => Some((show(l), show(r))),
        _ => None,
    }).collect();
    let when = |t: &Term| show(&call(AND, &one(LAYER.well_formed, &V0), t));
    let printed = one(LAYER.print, &V0);
    assert_eq!(stated, [
        (when(&one(LAYER.parse, &printed)), when(&V0)),
        // So a text that a program prints as is valid, and says that program.
        (when(&one(LAYER.tokenize, &printed)), when(&printed)),
    ]);
}
