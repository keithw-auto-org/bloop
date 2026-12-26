//! The symbols on the Bloop printer's stack, which say what the grammar
//! expects next. `lib/printer.md` describes each one.
//!
//! This is the only place that says what they are and how they are encoded.
//! The build script includes it to generate the printer, and proofs about
//! the printer use it too.

// Derive the encoding (enum discriminant) and the order together.
macro_rules! symbols {
    ($($name:ident),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Sym { $($name),+ }
        /// Every symbol, in the order of their codes.
        pub const SYMBOLS: &[Sym] = &[$(Sym::$name),+];
    };
}

// An empty stack reads as all zeros, so Err must come first.
symbols! {
    Err, Cmd, Cmd0, Cmd1, Nl,
    TermF, TermF0, TermF1, TermR, TermR0, TermR1, BitF, BitR,
    IdxM, IdxD, Fact, Eqn, Case, Case1,
    PathS, PathS0, PathS1, Path, Path0, Path1, Just,
}

/// The most bits that an index has.
pub const INDEX_BITS: usize = 32;

/// The number of bits in a symbol's code.
pub const SYMBOL_BITS: usize = 5;
const _: () = assert!(Sym::Err as usize == 0 && SYMBOLS.len() <= 1 << SYMBOL_BITS);

impl Sym {
    /// The symbol's code, as `0`s and `1`s.
    pub fn code(self) -> String {
        format!("{:0width$b}", self as usize, width = SYMBOL_BITS)
    }
}

/// The codes of some symbols, the top of the stack first.
pub fn stack_code(syms: &[Sym]) -> String {
    syms.iter().map(|s| s.code()).collect()
}
