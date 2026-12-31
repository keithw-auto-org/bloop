use bloop::{Command, Term, check_commands};
use bloop_named_text::LAYER;
use bloop_prove::*;

const AND: u32 = 0;

/// The last of the six equations of a layer, for named text.
#[test]
fn the_canonical_version_is_well_formed() {
    let program = bloop_proofs::named_text::canonical::prove();
    check_commands(program.clone()).unwrap();
    let stated: Vec<_> = program.iter().filter_map(|command| match command {
        Command::Qed(_, l, r) => Some((show(l), show(r))),
        _ => None,
    }).collect();
    let yes = lit("1", &E);
    let when = |t: &Term| show(&call(AND, &one(LAYER.well_formed, &V0), t));
    let canonical = one(LAYER.well_formed, &one(LAYER.canonicalize, &V0));
    assert_eq!(stated, [(when(&call(AND, &canonical, &yes)), when(&yes))]);
}
