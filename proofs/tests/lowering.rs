use bloop::{Command, Term, check_commands};
use bloop_named_text::functions::*;
use bloop_prove::*;

/// Three of the six equations of a layer, about lowering.
#[test]
fn lowering() {
    let program = bloop_proofs::named_text::lowering::prove();
    check_commands(program.clone()).unwrap();
    let stated: Vec<_> = program.iter().filter_map(|command| match command {
        Command::Qed(_, l, r) => Some((show(l), show(r))),
        _ => None,
    }).collect();
    const AND: u32 = 0;
    let of = |f: u32, x: &Term| one(f, x);
    let when = |t: &Term| call(AND, &of(NAMED_WELL_FORMED, &V0), t);
    let (lower, canonical) = (of(NAMED_LOWER, &V0), of(NAMED_CANONICALIZE, &V0));
    let bloop = of(bloop_raw_text::LAYER.well_formed, &lower);
    let equations = [
        // Lowering ignores what canonicalize changes. That's true of any string.
        (of(NAMED_LOWER, &canonical), lower.clone()),
        // The canonical version of a program only depends on what it lowers to.
        (when(&canonical), when(&of(NAMED_LIFT, &lower))),
        // And that is a Bloop program.
        (when(&call(AND, &bloop, &lit("1", &E))), when(&lit("1", &E))),
    ];
    assert_eq!(stated, equations.map(|(l, r)| (show(&l), show(&r))));
}
