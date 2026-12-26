//! Runs functions written in Bloop, on bits or on text. The build script
//! includes this too, to have the printer print its own definitions.

use bloop::{Checker, Command, Tail, Term};

/// Some definitions, whose functions are run by having a checker normalize
/// calls of them.
pub struct Runner(Checker);

impl Runner {
    pub fn new(definitions: &[Command]) -> Runner {
        let mut checker = Checker::default();
        for cmd in definitions {
            checker.run(cmd).expect("the definitions are valid");
        }
        Runner(checker)
    }

    /// The value of `f x e`.
    pub fn call(&mut self, f: u32, x: Vec<bool>) -> Vec<bool> {
        let call = Term::call(f, Term::literal(x), Term::e());
        let mut value = self.0.normalize(&call).expect("the function is defined");
        assert_eq!(value.tail, Tail::E, "a call without variables gives a literal");
        std::mem::take(&mut value.bits)
    }
}

/// Text as bits: each byte, least significant bit first.
#[allow(dead_code)]
pub fn text_bits(text: &[u8]) -> Vec<bool> {
    text.iter().flat_map(|&byte| (0..8).map(move |i| byte >> i & 1 == 1)).collect()
}

/// Bits as text.
pub fn bits_text(bits: &[bool]) -> Vec<u8> {
    assert_eq!(bits.len() % 8, 0, "text is whole bytes");
    let byte = |bits: &[bool]| bits.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b));
    bits.chunks(8).map(byte).collect()
}
