//! A helper printer for canonical ASCII, written in Rust, for tests only.
//!
//! The Bloop printer defines canonical ASCII, and what is proved about it
//! can't say that its text looks the way it was meant to. This was written
//! separately, so that the tests can compare the two.

use bloop::{Case, Command, Eqn, Fact, Step, Tail, Term};

/// Prints a program in canonical ASCII, if this is right about what that is.
///
/// Panics if a rewrite has an empty path, which no program does.
pub fn helper_print(commands: &[Command]) -> String {
    let mut out = String::new();
    for cmd in commands {
        let mut atoms = Vec::new();
        command_atoms(cmd, &mut atoms);
        out.push_str(&atoms.join(" "));
        out.push('\n');
    }
    out
}

fn command_atoms(cmd: &Command, atoms: &mut Vec<String>) {
    match cmd {
        Command::Define(bodies) => {
            atoms.push("define".into());
            bodies.iter().for_each(|t| term_atoms(t, atoms));
        }
        Command::Rewrite(fact, path, eqn) => {
            atoms.push("rewrite".into());
            fact_atoms(fact, atoms);
            assert!(!path.is_empty(), "a rewrite has an empty path");
            atoms.push(path.iter().map(|step| step_letter(*step)).collect());
            if let Some(eqn) = eqn {
                atoms.push(eqn_atom(*eqn));
            }
        }
        Command::Induct(f, p, t, facts) => {
            atoms.push("induct".into());
            atoms.push(format!("f{f}"));
            term_atoms(p, atoms);
            term_atoms(t, atoms);
            facts.iter().for_each(|fact| fact_atoms(fact, atoms));
        }
        Command::Qed(eqn, lhs, rhs) => {
            atoms.push("qed".into());
            atoms.push(eqn_atom(*eqn));
            term_atoms(lhs, atoms);
            term_atoms(rhs, atoms);
        }
    }
}

fn step_letter(step: Step) -> char {
    match step {
        Step::S => 'S',
        Step::A => 'A',
        Step::B => 'B',
    }
}

/// A term's atoms: leading bits are written together, followed by a dot
/// before a variable or call, or nothing before `e`.
fn term_atoms(t: &Term, atoms: &mut Vec<String>) {
    atoms.extend(t.atoms().map(|t| {
        let bits: String = t.bits.iter().map(|&b| if b { '1' } else { '0' }).collect();
        let dot = if bits.is_empty() { "" } else { "." };
        match &t.tail {
            Tail::E if bits.is_empty() => "e".into(),
            Tail::E => bits,
            Tail::Var(x) => format!("{bits}{dot}v{x}"),
            Tail::Call(f, ..) => format!("{bits}{dot}f{f}"),
        }
    }));
}

fn fact_atoms(fact: &Fact, atoms: &mut Vec<String>) {
    match fact {
        Fact::Eqn(eqn) => atoms.push(eqn_atom(*eqn)),
        Fact::Term(t) => term_atoms(t, atoms),
    }
}

fn eqn_atom(eqn: Eqn) -> String {
    match eqn {
        Eqn::Fn(f, case) => {
            let case = match case {
                Case::E => 'e',
                Case::Zero => '0',
                Case::One => '1',
            };
            format!("f{f}@{case}")
        }
        Eqn::Thm(n) => format!("t{n}"),
    }
}
