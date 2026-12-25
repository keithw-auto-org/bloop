//! Runs the Bloop printer. The build script includes this too, to have the
//! printer print its own definitions.

use bloop::{Checker, Command, Eqn, Fact, Step, Term};

/// The Bloop printer, run by having a checker normalize calls of it.
///
/// Printing a whole program as one call takes memory for every bit of it. But
/// it is proved that if a program's text has no NUL, the text of whatever
/// comes after it follows (see `joining_statement` in the `proofs` crate). So
/// a program can be printed one command at a time.
pub struct Printer {
    checker: Checker,
    print: u32,
    printed: u32,
}

impl Printer {
    /// The printer with these definitions, whose main function is `print`.
    pub fn new(definitions: Vec<Command>, print: u32) -> Printer {
        let mut checker = Checker::default();
        for cmd in definitions {
            checker.run(&cmd).expect("the printer's definitions are valid");
        }
        Printer { checker, print, printed: 0 }
    }

    /// The text for some bits, which need not be a well-formed program.
    pub fn print(&mut self, program: &[bool]) -> Vec<u8> {
        let print = Term::call(self.print, Term::literal(program.to_vec()), Term::e());
        let normalize = Command::Rewrite(Fact::Term(print), vec![Step::B], None);
        self.checker.run(&normalize).expect("a term can always be normalized");
        let theorem = Eqn::Thm(self.printed);
        let (_, text) = self.checker.statement(theorem).expect("it was just made");
        self.checker.forget(self.printed);
        self.printed += 1;
        let byte = |bits: &[bool]| bits.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b));
        text.bits.chunks(8).map(byte).collect()
    }
}
