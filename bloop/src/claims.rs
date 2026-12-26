//! Whether a program proves some claims, whoever made it, and however.

use crate::{Command, Result, Tail, Term, check_commands};

/// Checks that `program` is accepted, and proves what `claims` says. That is a
/// program without a proof: the functions that the claims are about, and a
/// `qed` for each claim, where it doesn't matter which theorem that cites.
///
/// The program may define more functions, and state more. But it has to start
/// with the same functions, since the claims refer to them by number.
pub fn check_claims(claims: &[Command], program: Vec<Command>) -> Result<()> {
    let (mut functions, mut statements) = (Vec::new(), Vec::new());
    for cmd in claims {
        match cmd {
            Command::Define(_) => functions.push(cmd),
            // A claim can only be about functions that were defined before it.
            Command::Qed(_, l, r) if within(l, functions.len()) && within(r, functions.len()) => {
                statements.push([l, r]);
            }
            Command::Qed(..) => return Err("a claim is about a function without a definition".into()),
            Command::Rewrite(..) | Command::Induct(..) => {
                return Err("claims don't have proofs".into());
            }
        }
    }
    let defined: Vec<&Command> =
        program.iter().filter(|cmd| matches!(cmd, Command::Define(_))).collect();
    if !defined.starts_with(&functions) {
        return Err("the program's functions aren't the ones that the claims are about".into());
    }
    for (i, claim) in statements.iter().enumerate() {
        let states = |cmd: &Command| matches!(cmd, Command::Qed(_, l, r) if [l, r] == *claim);
        if !program.iter().any(states) {
            return Err(format!("the program doesn't state claim {i}"));
        }
    }
    check_commands(program)
}

/// Whether `t` only calls the first `count` functions.
fn within(t: &Term, count: usize) -> bool {
    t.atoms().all(|t| !matches!(t.tail, Tail::Call(f, ..) if f as usize >= count))
}
