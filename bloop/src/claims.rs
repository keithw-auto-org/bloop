//! Whether a program proves some claims, whoever made it, and however.

use crate::hash::HashSet;
use crate::store::{Id, Store};
use crate::{Command, Result, Tail, Term, check_commands};

/// Checks that `program` is accepted, and proves what `claims` says. That is a
/// program without a proof: the functions that the claims are about, and a
/// `qed` for each claim, where it doesn't matter which theorem that cites.
///
/// The program may define more functions, and state more. But it has to start
/// with the same functions, since the claims refer to them by number.
pub fn check_claims(claims: &[Command], program: Vec<Command>) -> Result<()> {
    // In a store, the same terms have the same ids.
    let mut store = Store::default();
    let claimed = said(&mut store, claims);
    let proved = said(&mut store, &program);
    if claims.iter().any(|cmd| !matches!(cmd, Command::Define(_) | Command::Qed(..))) {
        return Err("claims don't have proofs".into());
    }
    if !claimed.can_be_understood {
        return Err("a claim is about a function without a definition".into());
    }
    if !proved.functions.starts_with(&claimed.functions) {
        return Err("the program's functions aren't the ones that the claims are about".into());
    }
    let statements: HashSet<[Id; 2]> = proved.statements.into_iter().collect();
    if let Some(i) = claimed.statements.iter().position(|claim| !statements.contains(claim)) {
        return Err(format!("the program doesn't state claim {i}"));
    }
    check_commands(program)
}

/// What a program defines and states.
#[derive(Default)]
struct Said {
    functions: Vec<[Id; 3]>,
    statements: Vec<[Id; 2]>,
    /// Whether each statement is only about functions defined before it.
    can_be_understood: bool,
}

fn said(store: &mut Store, program: &[Command]) -> Said {
    let mut said = Said { can_be_understood: true, ..Said::default() };
    for cmd in program {
        match cmd {
            Command::Define(bodies) => {
                said.functions.push(bodies.each_ref().map(|t| store.add(t)));
            }
            Command::Qed(_, l, r) => {
                let count = said.functions.len();
                said.can_be_understood &= within(l, count) && within(r, count);
                said.statements.push([l, r].map(|t| store.add(t)));
            }
            Command::Rewrite(..) | Command::Induct(..) => {}
        }
    }
    said
}

/// Whether `t` only calls the first `count` functions.
fn within(t: &Term, count: usize) -> bool {
    t.atoms().all(|t| !matches!(t.tail, Tail::Call(f, ..) if f as usize >= count))
}
