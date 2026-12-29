//! The parser's reader, which the proof shows to undo the printer.

use bloop::Term;
use bloop_raw_text::functions::*;
use bloop_prove::*;

/// Text as bits, each byte's least significant first.
pub fn ascii(s: &str) -> String {
    s.bytes().flat_map(|b| (0..8).map(move |i| if b >> i & 1 == 1 { '1' } else { '0' })).collect()
}

/// The bits that the reader gives for the text t, from the state s.
pub fn read_from(t: &Term, s: &Term) -> Term {
    call(READ_FROM, t, s)
}
