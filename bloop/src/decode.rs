//! Decoding the binary format: a prefix code read in one left-to-right pass.

use crate::term::Builder;
use crate::{Atom, Case, Command, Eqn, Fact, Head, Result, Step, Term};
#[cfg(verus_only)]
use crate::language::{
    self, Bits, Program, bits_in, encode, encode_command, encode_eqn, encode_fact, encode_path,
    encode_term, holds, index, zeros,
};
#[cfg(verus_only)]
use crate::proof::{self, Part};
#[cfg(verus_only)]
use crate::unambiguous as unique;
#[cfg(verus_only)]
use vstd::arithmetic::power2::*;
#[cfg(not(verus_only))]
use verus_builtin_macros::verus;
#[cfg(verus_only)]
use vstd::prelude::*;

verus! {

/// The bits in the bytes from one position to another, the lowest of each first.
pub fn bits_of(bytes: &[u8], from: usize, to: usize) -> (bits: Vec<bool>)
    requires from <= to <= bytes@.len(),
    ensures bits@ == bits_in(bytes@.subrange(from as int, to as int)),
{
    let mut bits: Vec<bool> = Vec::new();
    let mut i = from;
    proof { assert(bits@ =~= bits_in(bytes@.subrange(from as int, i as int))); }
    while i < to
        invariant
            from <= i <= to <= bytes@.len(),
            bits@ == bits_in(bytes@.subrange(from as int, i as int)),
        decreases to - i,
    {
        let byte = bytes[i];
        let ghost before = bits@;
        let mut j: u8 = 0;
        while j < 8
            invariant
                from <= i < bytes@.len(),
                byte == bytes@[i as int],
                j <= 8,
                before == bits_in(bytes@.subrange(from as int, i as int)),
                bits@ == before + Seq::new(j as nat, |k: int| (byte >> (k as u8)) & 1 == 1),
            decreases 8 - j,
        {
            bits.push(byte >> j & 1 == 1);
            j += 1;
            proof {
                assert(bits@ =~= before + Seq::new(j as nat, |k: int| (byte >> (k as u8)) & 1 == 1));
            }
        }
        i += 1;
        proof { assert(bits@ =~= bits_in(bytes@.subrange(from as int, i as int))); }
    }
    bits
}

/// Strips the storage padding (a `1`, then zeros to the byte boundary) and
/// returns the program's bits.
///
/// Bits are read least significant first, so bit `i` of the program is bit
/// `i % 8` of byte `i / 8`. Read as one little-endian integer, the file is
/// then the program's bits as a Bloop numeral, followed by a final 1 bit as the end marker.
pub fn unpad(bytes: &[u8]) -> (r: Result<Vec<bool>>)
    ensures match r {
        Ok(bits) => holds(bytes@, bits@),
        Err(_) => forall|bits: Bits| !holds(bytes@, bits),
    },
{
    let mut bits = bits_of(bytes, 0, bytes.len());
    proof { assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@); }
    // The end marker is the last 1.
    let ghost all = bits@;
    let mut end = bits.len();
    while end > 0 && !bits[end - 1]
        invariant
            end <= bits.len(),
            bits@ == all,
            forall|k: int| end <= k < all.len() ==> !#[trigger] all[k],
        decreases end,
    {
        end -= 1;
    }
    if end == 0 || bits.len() - end > 7 {
        proof {
            assert forall|b: Bits| !holds(bytes@, b) by {
                if holds(bytes@, b) {
                    assert(all[b.len() as int]);
                }
            }
        }
        return Err(error("missing or misplaced end-of-program marker"));
    }
    bits.truncate(end - 1);
    proof {
        assert(all =~= bits@ + seq![true] + zeros((all.len() - end) as nat));
    }
    Ok(bits)
}

/// Decodes a program stored in bytes.
pub fn decode_bytes(bytes: &[u8]) -> (r: Result<Vec<Command>>)
    ensures r matches Ok(p) ==> holds(bytes@, encode(proof::program(p@))),
{
    read_all(Packed::new(bytes)?)
}

/// Splits off the bits of a program's first command.
pub fn split_first(bits: &[bool]) -> (r: Result<(&[bool], &[bool])>)
    ensures match r {
        Ok((first, rest)) => bits@ == first@ + rest@
            && exists|c: Command| first@ == encode_command(#[trigger] proof::command(c)),
        Err(_) => !proof::starts_with_a_command(bits@),
    },
{
    let mut r = Reader { bits, pos: 0 };
    proof { assert(r.rest() =~= bits@); }
    let _command = r.command()?;
    proof { r.is_after(encode_command(proof::command(_command)), bits@); }
    Ok(bits.split_at(r.pos))
}

/// Decodes a whole program into its commands.
///
/// This gives the program whose encoding the bits are, and fails if there is
/// none, or only ones with an empty path.
pub fn decode(bits: &[bool]) -> (r: Result<Vec<Command>>)
    ensures match r {
        Ok(p) => encode(proof::program(p@)) == bits@ && proof::has_paths(proof::program(p@)),
        Err(_) => forall|p: Program| #[trigger] encode(p) == bits@ ==> !proof::has_paths(p),
    },
{
    read_all(bits)
}

fn read_all<S: Source>(bits: S) -> (r: Result<Vec<Command>>)
    ensures match r {
        Ok(p) => encode(proof::program(p@)) == bits.all() && proof::has_paths(proof::program(p@)),
        Err(_) => forall|p: Program| #[trigger] encode(p) == bits.all() ==> !proof::has_paths(p),
    },
{
    let mut stream = Stream::new(bits);
    let mut commands: Vec<Command> = Vec::new();
    proof { assert(proof::program(commands@) =~= seq![]); }
    loop
        invariant
            stream.ok(), stream.bits() == bits.all(), stream.done() == proof::program(commands@),
        decreases stream.left(),
    {
        let ghost before = proof::program(commands@);
        match stream.next()? {
            Some(command) => {
                commands.push(command);
                proof {
                    assert(proof::program(commands@) =~= before.push(proof::command(command)));
                }
            }
            None => return Ok(commands),
        }
    }
}

/// Whether these bits are a program, without keeping it.
pub fn is_program(bits: &[bool]) -> (yes: bool)
    ensures yes == exists|p: Program| bits@ == #[trigger] encode(p) && proof::has_paths(p),
{
    let mut stream = Stream::new(bits);
    loop
        invariant stream.ok(), stream.bits() == bits@,
        decreases stream.left(),
    {
        match stream.next() {
            Ok(Some(_)) => {}
            Ok(None) => return true,
            Err(_) => return false,
        }
    }
}

/// The commands of a program, one at a time.
pub struct Stream<S: Source> {
    reader: Reader<S>,
    /// Those that were read.
    #[cfg(verus_only)]
    done: Ghost<Program>,
}

impl<S: Source> Stream<S> {
    pub closed spec fn ok(self) -> bool {
        &&& self.reader.ok()
        &&& encode(self.done@) + self.reader.rest() == self.bits()
        &&& proof::has_paths(self.done@)
    }

    pub closed spec fn bits(self) -> Bits {
        self.reader.bits.all()
    }

    pub closed spec fn done(self) -> Program {
        self.done@
    }

    pub closed spec fn left(self) -> nat {
        self.reader.rest().len()
    }

    pub fn new(bits: S) -> (s: Stream<S>)
        ensures s.ok(), s.bits() == bits.all(), s.done() == Seq::<language::Command>::empty(),
    {
        let ghost none: Program = seq![];
        let s = Stream {
            reader: Reader { bits, pos: 0 },
            #[cfg(verus_only)]
            done: Ghost(none),
        };
        proof {
            assert(s.reader.rest() =~= bits.all());
            assert(encode(s.done@) + s.reader.rest() =~= bits.all());
        }
        s
    }

    /// The next command, or nothing at the end.
    pub fn next(&mut self) -> (r: Result<Option<Command>>)
        requires old(self).ok(),
        ensures
            r is Ok ==> final(self).bits() == old(self).bits(),
            r matches Ok(Some(c)) ==> final(self).ok() && final(self).left() < old(self).left()
                && final(self).done() == old(self).done().push(proof::command(c)),
            r matches Ok(None) ==> final(self).done() == old(self).done()
                && encode(final(self).done()) == final(self).bits()
                && proof::has_paths(final(self).done()),
            r is Err ==> forall|p: Program| #[trigger] encode(p) == old(self).bits()
                ==> !proof::has_paths(p),
    {
        if self.reader.pos == self.reader.bits.len() {
            proof {
                assert(self.reader.rest() =~= seq![]);
                assert(encode(self.done@) + self.reader.rest() =~= encode(self.done@));
            }
            return Ok(None);
        }
        let ghost (before, rest) = (self.done@, self.reader.rest());
        proof { proof::no_command_no_program(before, rest); }
        let command = self.reader.command()?;
        proof {
            let c = proof::command(command);
            proof::encode_push(before, c);
            self.done@ = before.push(c);
            assert(encode(before) + rest =~= encode(before) + encode_command(c) + self.reader.rest());
            assert(rest.len() == encode_command(c).len() + self.reader.rest().len());
        }
        Ok(Some(command))
    }
}

/// Bits that can be read, wherever they are.
pub trait Source: Copy {
    spec fn all(self) -> Bits;

    fn len(&self) -> (n: usize)
        ensures n == self.all().len();

    fn at(&self, i: usize) -> (b: bool)
        requires i < self.all().len(),
        ensures b == self.all()[i as int];
}

impl<'a> Source for &'a [bool] {
    open spec fn all(self) -> Bits {
        self@
    }

    fn len(&self) -> usize {
        (**self).len()
    }

    #[inline(always)]
    fn at(&self, i: usize) -> bool {
        self[i]
    }
}

/// The bits of a program, in the bytes of a file. They don't have to be unpacked, which
/// would take eight times as much memory.
#[derive(Clone, Copy)]
#[verifier::external_derive]
pub struct Packed<'a> {
    bytes: &'a [u8],
    len: usize,
}

impl<'a> Packed<'a> {
    #[verifier::type_invariant]
    spec fn ok(self) -> bool {
        self.len <= 8 * self.bytes@.len()
    }

    pub closed spec fn in_bytes(self) -> Bits {
        bits_in(self.bytes@).take(self.len as int)
    }

    /// The program in a file: all bits before the last 1.
    pub fn new(bytes: &'a [u8]) -> (r: Result<Packed<'a>>)
        ensures match r {
            Ok(bits) => holds(bytes@, bits.in_bytes()),
            Err(_) => bytes@.len() <= usize::MAX / 8 ==> forall|bits: Bits| !holds(bytes@, bits),
        },
    {
        let count = bytes.len();
        let ghost all = bits_in(bytes@);
        if count == 0 || count > usize::MAX / 8 || bytes[count - 1] == 0 {
            proof {
                if count == 0 {
                    assert forall|b: Bits| !holds(bytes@, b) by {
                        if holds(bytes@, b) { assert(all.len() > 0); }
                    }
                } else if bytes@[count - 1] == 0 {
                    assert forall|b: Bits| !holds(bytes@, b) by {
                        if holds(bytes@, b) {
                            let i = b.len() as int;
                            let m = choose|m: nat| m < 8 && all == b + seq![true] + #[trigger] zeros(m);
                            assert(all.len() == i + 1 + m && all.len() == 8 * count);
                            assert(all[i]);
                            assert(i / 8 == count - 1);
                            let k = (i % 8) as u8;
                            assert((0u8 >> k) & 1 == 0) by (bit_vector);
                        }
                    }
                }
            }
            return Err(error("missing or misplaced end-of-program marker"));
        }
        let last = bytes[count - 1];
        let mut j: u8 = 7;
        proof {
            assert forall|k: u8| #[trigger] (last >> k) & 1 == 0 || (last >> k) & 1 == 1 by {
                assert((last >> k) & 1 == 0 || (last >> k) & 1 == 1) by (bit_vector);
            }
        }
        while last >> j & 1 == 0
            invariant_except_break
                j <= 7,
            invariant
                j <= 7, last != 0, forall|k: u8| j < k <= 7 ==> #[trigger] (last >> k) & 1 == 0,
                forall|k: u8| #[trigger] (last >> k) & 1 == 0 || (last >> k) & 1 == 1,
            ensures last >> j & 1 == 1,
            decreases j,
        {
            if j == 0 {
                proof {
                    assert(last == 0) by {
                        assert((last >> 1) & 1 == 0 && (last >> 2) & 1 == 0 && (last >> 3) & 1 == 0);
                        assert((last >> 4) & 1 == 0 && (last >> 5) & 1 == 0 && (last >> 6) & 1 == 0);
                        assert((last >> 7) & 1 == 0 && (last >> 0) & 1 == 0);
                        assert(last == 0) by (bit_vector)
                            requires
                                (last >> 0u8) & 1 == 0, (last >> 1u8) & 1 == 0, (last >> 2u8) & 1 == 0,
                                (last >> 3u8) & 1 == 0, (last >> 4u8) & 1 == 0, (last >> 5u8) & 1 == 0,
                                (last >> 6u8) & 1 == 0, (last >> 7u8) & 1 == 0;
                    }
                }
                break;
            }
            j -= 1;
        }
        let len = 8 * (count - 1) + j as usize;
        proof {
            let rest = (7 - j) as nat;
            assert(all.len() == 8 * count);
            assert(all[len as int]) by {
                assert(len as int / 8 == count - 1 && len as int % 8 == j);
            }
            assert(all =~= all.take(len as int) + seq![true] + zeros(rest)) by {
                assert forall|i: int| len < i < all.len() implies !#[trigger] all[i] by {
                    assert(i / 8 == count - 1);
                    let k = (i % 8) as u8;
                    assert((last >> k) & 1 == 0);
                }
            }
        }
        Ok(Packed { bytes, len })
    }
}

impl<'a> Source for Packed<'a> {
    open spec fn all(self) -> Bits {
        self.in_bytes()
    }

    #[inline(always)]
    fn len(&self) -> usize {
        proof { use_type_invariant(self); }
        self.len
    }

    #[inline(always)]
    fn at(&self, i: usize) -> bool {
        proof { use_type_invariant(self); }
        let bit = (i % 8) as u8;
        self.bytes[i / 8] >> bit & 1 == 1
    }
}

/// Some bits, and how many of them have been read.
struct Reader<S: Source> {
    bits: S,
    pos: usize,
}

#[verifier::external_body]
pub(crate) fn error(why: &str) -> String {
    why.into()
}

fn truncated() -> String {
    error("program ends partway through a command")
}

// Each of these reads one thing. If it can, the bits are the encoding of that,
// followed by what is left. If it can't, no encoding of such a thing, followed
// by anything, is what the bits are.
impl<S: Source> Reader<S> {
    spec fn ok(self) -> bool {
        self.pos <= self.bits.all().len()
    }

    /// The bits that are left.
    spec fn rest(self) -> Bits {
        self.bits.all().skip(self.pos as int)
    }

    /// Whether this is what is left of `before` after reading `read`.
    spec fn after(self, before: Reader<S>, read: Bits) -> bool {
        self.ok() && self.bits == before.bits && before.pos <= self.pos
            && before.rest() == read + self.rest()
    }

    proof fn is_after(self, read: Bits, all: Bits)
        requires self.ok(), all == self.bits.all(), all == read + self.rest(),
        ensures all.subrange(0, self.pos as int) == read,
    {
        assert(all.len() == read.len() + self.rest().len());
        assert(all.subrange(0, self.pos as int) =~= read);
    }

    fn bit(&mut self) -> (r: Result<bool>)
        requires old(self).ok(),
        ensures match r {
            Ok(b) => final(self).after(*old(self), seq![b]) && old(self).pos < final(self).pos,
            Err(_) => old(self).rest().len() == 0,
        },
    {
        if self.pos == self.bits.len() {
            return Err(truncated());
        }
        let b = self.bits.at(self.pos);
        self.pos += 1;
        proof { assert(old(self).rest() =~= seq![b] + self.rest()); }
        Ok(b)
    }

    fn tag(&mut self) -> (r: Result<(bool, bool)>)
        requires old(self).ok(),
        ensures match r {
            Ok((a, b)) => final(self).after(*old(self), seq![a, b]) && old(self).pos < final(self).pos,
            Err(_) => old(self).rest().len() < 2,
        },
    {
        if self.bits.len() - self.pos < 2 {
            return Err(truncated());
        }
        let (a, b) = (self.bits.at(self.pos), self.bits.at(self.pos + 1));
        self.pos += 2;
        proof { assert(old(self).rest() =~= seq![a, b] + self.rest()); }
        Ok((a, b))
    }

    /// `(1 b)* 0`: a numeral of at most 32 bits, least significant bit first, with
    /// no trailing zero.
    fn index(&mut self) -> (r: Result<u32>)
        requires old(self).ok(),
        ensures match r {
            Ok(n) => final(self).after(*old(self), index(n as nat)) && old(self).pos < final(self).pos,
            Err(_) => forall|n: u32, after: Bits| old(self).rest() != #[trigger] (index(n as nat) + after),
        },
    {
        // The number so far, and what a 1 is worth in the next bit.
        let (mut n, mut worth, mut last) = (0u32, 1u64, true);
        let ghost mut w: nat = 0;
        let ghost start = self.rest();
        proof {
            lemma2_to64();
            assert(start =~= proof::pairs(0, 0) + self.rest());
        }
        loop
            invariant
                self.ok(),
                self.bits == old(self).bits,
                old(self).pos <= self.pos,
                start == old(self).rest(),
                start == proof::pairs(n as nat, w) + self.rest(),
                w <= 32,
                worth == pow2(w),
                n < worth,
                last <==> (w > 0 ==> n >= pow2((w - 1) as nat)),
            decreases self.bits.all().len() - self.pos,
        {
            let ghost (rest, m) = (self.rest(), n as nat);
            proof {
                // Any index here has to go on with what is left.
                assert forall|k: u32, after: Bits| start == #[trigger] (index(k as nat) + after)
                    implies index(proof::high(k as nat, w)) + after == rest
                        && (w > 0 && rest.len() > 0 && !rest[0] ==> n >= pow2((w - 1) as nat)) by {
                    proof::index_goes_on(k as nat, after, m, w, rest);
                }
                lemma2_to64();
            }
            if !self.bit()? {
                proof {
                    assert(rest[0] == false);
                    if last {
                        proof::pairs_end(m, w);
                        assert(start =~= index(m) + self.rest());
                    }
                }
                return if last { Ok(n) } else { Err(error("index has a trailing zero")) };
            }
            proof { assert(rest[0]); }
            if worth == 1 << 32 {
                proof {
                    assert(1u64 << 32 == 0x1_0000_0000) by (bit_vector);
                    assert(w == 32) by {
                        if w < 32 { lemma_pow2_strictly_increases(w, 32); }
                    }
                    assert forall|k: u32, after: Bits| start != #[trigger] (index(k as nat) + after) by {
                        if start == index(k as nat) + after {
                            proof::high_of_small(k as nat, 32);
                            assert((index(0) + after)[0] == false);
                        }
                    }
                }
                return Err(error("index too large"));
            }
            let ghost one = self.rest();
            last = self.bit()?;
            proof {
                assert(1u64 << 32 == 0x1_0000_0000) by (bit_vector);
                assert(w < 32) by {
                    if w == 32 { assert(worth == 0x1_0000_0000); }
                }
                lemma_pow2_unfold(w + 1);
                if w + 1 < 32 { lemma_pow2_strictly_increases(w + 1, 32); }
                proof::pairs_push(m, w, last);
                assert(start =~= proof::pairs(m, w) + seq![true, last] + self.rest());
            }
            if last {
                n += worth as u32;
            }
            worth *= 2;
            proof { w = w + 1; }
        }
    }

    /// An atom of a term: leading bits (`01 b` each), then `e`, a variable, or
    /// a function.
    fn atom(&mut self) -> (r: Result<Atom>)
        requires old(self).ok(),
        ensures match r {
            Ok(atom) => final(self).after(*old(self), proof::encode_atom(atom.bits@, atom.head))
                && old(self).pos < final(self).pos,
            Err(_) => forall|bits: Bits, head: Head, after: Bits|
                old(self).rest() != #[trigger] (proof::encode_atom(bits, head) + after),
        },
    {
        let mut bits: Vec<bool> = Vec::new();
        let ghost start = self.rest();
        proof { assert(start =~= proof::literal(bits@) + self.rest()); }
        while self.bits.len() - self.pos > 2 && !self.bits.at(self.pos) && self.bits.at(self.pos + 1)
            invariant
                self.ok(),
                self.bits == old(self).bits,
                old(self).pos <= self.pos,
                start == old(self).rest(),
                start == proof::literal(bits@) + self.rest(),
            decreases self.bits.all().len() - self.pos,
        {
            let ghost rest = self.rest();
            let b = self.bits.at(self.pos + 2);
            proof { proof::literal_push(bits@, b); }
            bits.push(b);
            self.pos += 3;
            proof {
                assert(rest =~= seq![false, true, b] + self.rest());
                assert(start =~= proof::literal(bits@) + self.rest());
            }
        }
        let ghost (rest, before) = (self.rest(), *self);
        proof {
            // Any atom here has these bits, and then goes on with what is left.
            assert forall|b: Bits, h: Head, after: Bits|
                start == #[trigger] (proof::encode_atom(b, h) + after)
                implies rest == proof::encode_atom(b.skip(bits@.len() as int), h) + after by {
                proof::atom_goes_on(b, h, after, bits@, rest);
            }
            proof::atoms_start(rest);
        }
        let head = match self.tag()? {
            (false, false) => Head::E,
            (false, true) => {
                // Without its bit.
                proof { assert(rest[0] == false && rest[1] == true); }
                return Err(truncated());
            }
            (true, false) => {
                let ghost left = self.rest();
                proof { proof::heads_have_an_index(rest, false, left); }
                Head::Var(self.index()?)
            }
            (true, true) => {
                let ghost left = self.rest();
                proof { proof::heads_have_an_index(rest, true, left); }
                Head::Call(self.index()?)
            }
        };
        proof {
            assert(rest =~= proof::encode_head(head) + self.rest());
            assert(start =~= proof::encode_atom(bits@, head) + self.rest());
        }
        Ok(Atom { bits, head })
    }

    fn term(&mut self) -> (r: Result<Term>)
        requires old(self).ok(),
        ensures match r {
            Ok(t) => final(self).after(*old(self), encode_term(proof::term(t)))
                && old(self).pos < final(self).pos,
            Err(_) => forall|t: language::Term, after: Bits|
                old(self).rest() != #[trigger] (encode_term(t) + after),
        },
    {
        let mut term = Builder::new();
        let ghost start = self.rest();
        proof { assert(start =~= term.so_far() + self.rest()); }
        loop
            invariant
                self.ok(),
                self.bits == old(self).bits,
                old(self).pos <= self.pos,
                start == old(self).rest(),
                start == term.so_far() + self.rest(),
            decreases self.bits.all().len() - self.pos,
        {
            let ghost (rest, before) = (self.rest(), term);
            proof {
                assert forall|t: language::Term, after: Bits| start == #[trigger] (encode_term(t) + after)
                    implies exists|b: Bits, h: Head, a: Bits| rest == #[trigger] (proof::encode_atom(b, h) + a) by {
                    let (u, a) = before.needs_a_term(t, after, rest);
                    let (b, h, a) = proof::starts_with_an_atom(u, a);
                    assert(rest == proof::encode_atom(b, h) + a);
                }
            }
            let atom = self.atom()?;
            let ghost read = proof::encode_atom(atom.bits@, atom.head);
            if let Some(term) = term.add(atom) {
                proof { assert(start =~= before.so_far() + read + self.rest()); }
                return Ok(term);
            }
            proof { assert(start =~= before.so_far() + read + self.rest()); }
        }
    }

    fn fact(&mut self) -> (r: Result<Fact>)
        requires old(self).ok(),
        ensures match r {
            Ok(f) => final(self).after(*old(self), encode_fact(proof::fact(f)))
                && old(self).pos < final(self).pos,
            Err(_) => forall|f: language::Fact, after: Bits|
                old(self).rest() != #[trigger] (encode_fact(f) + after),
        },
    {
        let ghost start = self.rest();
        proof { proof::nothing_is_empty(start); }
        let named = self.bit()?;
        let ghost left = self.rest();
        proof { proof::fact_goes_on(start, named, left); }
        let fact = if named { Fact::Eqn(self.eqn()?) } else { Fact::Term(self.term()?) };
        proof { assert(start =~= encode_fact(proof::fact(fact)) + self.rest()); }
        Ok(fact)
    }

    /// An equation to rewrite by, or `None` to normalize.
    fn just(&mut self) -> (r: Result<Option<Eqn>>)
        requires old(self).ok(),
        ensures match r {
            Ok(e) => final(self).after(*old(self), unique::encode_how(proof::how(e)))
                && old(self).pos < final(self).pos,
            Err(_) => forall|e: Option<language::Eqn>, after: Bits|
                old(self).rest() != #[trigger] (unique::encode_how(e) + after),
        },
    {
        let ghost start = self.rest();
        proof { proof::nothing_is_empty(start); }
        let normalize = self.bit()?;
        let ghost left = self.rest();
        proof { proof::how_goes_on(start, normalize, left); }
        let how = if normalize { None } else { Some(self.eqn()?) };
        proof { assert(start =~= unique::encode_how(proof::how(how)) + self.rest()); }
        Ok(how)
    }

    fn eqn(&mut self) -> (r: Result<Eqn>)
        requires old(self).ok(),
        ensures match r {
            Ok(e) => final(self).after(*old(self), encode_eqn(proof::eqn(e)))
                && old(self).pos < final(self).pos,
            Err(_) => forall|e: language::Eqn, after: Bits|
                old(self).rest() != #[trigger] (encode_eqn(e) + after),
        },
    {
        let ghost start = self.rest();
        proof { proof::nothing_is_empty(start); }
        let theorem = self.bit()?;
        let ghost left = self.rest();
        proof { proof::eqn_goes_on(start, theorem, left); }
        let n = self.index()?;
        let ghost rest = self.rest();
        if theorem {
            proof { assert(start =~= encode_eqn(proof::eqn(Eqn::Thm(n))) + rest); }
            return Ok(Eqn::Thm(n));
        }
        proof { proof::eqn_has_a_case(start, left, n, rest); }
        let case = if !self.bit()? {
            Case::E
        } else if self.bit()? {
            Case::One
        } else {
            Case::Zero
        };
        proof {
            assert(rest =~= unique::encode_case(proof::case(case)) + self.rest());
            assert(start =~= encode_eqn(proof::eqn(Eqn::Fn(n, case))) + self.rest());
        }
        Ok(Eqn::Fn(n, case))
    }

    /// One or more letters, then `00`.
    fn path(&mut self) -> (r: Result<Vec<Step>>)
        requires old(self).ok(),
        ensures match r {
            Ok(p) => final(self).after(*old(self), encode_path(proof::path(p@)))
                && old(self).pos < final(self).pos && p@.len() > 0,
            Err(_) => forall|p: Seq<language::Step>, after: Bits| p.len() > 0
                ==> old(self).rest() != #[trigger] (encode_path(p) + after),
        },
    {
        let mut path: Vec<Step> = Vec::new();
        let ghost start = self.rest();
        proof {
            assert(proof::path(path@) =~= seq![]);
            assert(start =~= proof::letters(proof::path(path@)) + self.rest());
        }
        loop
            invariant
                self.ok(),
                self.bits == old(self).bits,
                old(self).pos <= self.pos,
                start == old(self).rest(),
                start == proof::letters(proof::path(path@)) + self.rest(),
            decreases self.bits.all().len() - self.pos,
        {
            let ghost (rest, before) = (self.rest(), proof::path(path@));
            proof {
                assert forall|p: Seq<language::Step>, after: Bits| start == #[trigger] (encode_path(p) + after)
                    implies p.len() >= before.len()
                        && rest == encode_path(p.skip(before.len() as int)) + after by {
                    proof::path_goes_on(p, after, before, rest);
                }
                proof::nothing_is_empty(rest);
            }
            let letter = match self.tag()? {
                (false, false) => {
                    if path.len() == 0 {
                        proof {
                            assert forall|p: Seq<language::Step>, after: Bits| p.len() > 0
                                implies start != #[trigger] (encode_path(p) + after) by {
                                if start == encode_path(p) + after {
                                    assert(p.skip(0) =~= p);
                                    let whole = encode_path(p) + after;
                                    assert(whole[0] == encode_path(p)[0]);
                                    assert(whole[1] == encode_path(p)[1]);
                                }
                            }
                        }
                        return Err(error("empty path"));
                    }
                    proof {
                        proof::letters_end(before);
                        assert(start =~= encode_path(before) + self.rest());
                    }
                    return Ok(path);
                }
                (false, true) => Step::S,
                (true, false) => Step::A,
                (true, true) => Step::B,
            };
            proof {
                proof::letters_push(before, proof::step(letter));
                assert(before.push(proof::step(letter)) =~= proof::path(path@.push(letter)));
                assert(start =~= proof::letters(before) + unique::encode_step(proof::step(letter)) + self.rest());
            }
            path.push(letter);
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn command(&mut self) -> (r: Result<Command>)
        requires old(self).ok(),
        ensures match r {
            Ok(c) => final(self).after(*old(self), encode_command(proof::command(c)))
                && old(self).pos < final(self).pos && proof::has_path(proof::command(c)),
            Err(_) => !proof::starts_with_a_command(old(self).rest()),
        },
    {
        // These are only needed by way of the facts about them.
        hide(encode_command);
        hide(encode_term);
        hide(encode_fact);
        hide(encode_eqn);
        hide(encode_path);
        hide(index);
        hide(proof::encode_parts);
        hide(proof::term);
        let ghost start = self.rest();
        proof { proof::nothing_is_empty(start); }
        let kind = self.tag()?;
        proof { proof::first_part(start, kind, self.rest()); }
        let command = match kind {
            (false, false) => {
                let ghost at0 = self.rest();
                let base = self.term()?;
                proof {
                    proof::next_part(
                        start, kind, 0, Part::Term(proof::term(base)), at0, self.rest(),
                    );
                }
                let ghost at1 = self.rest();
                let step0 = self.term()?;
                proof {
                    proof::next_part(
                        start, kind, 1, Part::Term(proof::term(step0)), at1, self.rest(),
                    );
                }
                let ghost at2 = self.rest();
                let step1 = self.term()?;
                proof {
                    proof::next_part(
                        start, kind, 2, Part::Term(proof::term(step1)), at2, self.rest(),
                    );
                }
                Command::Define([base, step0, step1])
            }
            (false, true) => {
                let ghost at0 = self.rest();
                let fact = self.fact()?;
                proof {
                    proof::next_part(
                        start, kind, 0, Part::Fact(proof::fact(fact)), at0, self.rest(),
                    );
                }
                let ghost at1 = self.rest();
                let path = self.path()?;
                proof {
                    proof::next_part(
                        start, kind, 1, Part::Path(proof::path(path@)), at1, self.rest(),
                    );
                }
                let ghost at2 = self.rest();
                let how = self.just()?;
                proof {
                    proof::next_part(start, kind, 2, Part::How(proof::how(how)), at2, self.rest());
                }
                Command::Rewrite(fact, path, how)
            }
            (true, false) => {
                let ghost at0 = self.rest();
                let f = self.index()?;
                proof { proof::next_part(start, kind, 0, Part::Index(f), at0, self.rest()); }
                let ghost at1 = self.rest();
                let p = self.term()?;
                proof {
                    proof::next_part(start, kind, 1, Part::Term(proof::term(p)), at1, self.rest());
                }
                let ghost at2 = self.rest();
                let t = self.term()?;
                proof {
                    proof::next_part(start, kind, 2, Part::Term(proof::term(t)), at2, self.rest());
                }
                let ghost at3 = self.rest();
                let fact = self.fact()?;
                proof {
                    proof::next_part(
                        start, kind, 3, Part::Fact(proof::fact(fact)), at3, self.rest(),
                    );
                }
                let ghost at4 = self.rest();
                let fact0 = self.fact()?;
                proof {
                    proof::next_part(
                        start, kind, 4, Part::Fact(proof::fact(fact0)), at4, self.rest(),
                    );
                }
                let ghost at5 = self.rest();
                let fact1 = self.fact()?;
                proof {
                    proof::next_part(
                        start, kind, 5, Part::Fact(proof::fact(fact1)), at5, self.rest(),
                    );
                }
                Command::Induct(f, p, t, [fact, fact0, fact1])
            }
            (true, true) => {
                let ghost at0 = self.rest();
                let eqn = self.eqn()?;
                proof {
                    proof::next_part(start, kind, 0, Part::Eqn(proof::eqn(eqn)), at0, self.rest());
                }
                let ghost at1 = self.rest();
                let l = self.term()?;
                proof {
                    proof::next_part(start, kind, 1, Part::Term(proof::term(l)), at1, self.rest());
                }
                let ghost at2 = self.rest();
                let r = self.term()?;
                proof {
                    proof::next_part(start, kind, 2, Part::Term(proof::term(r)), at2, self.rest());
                }
                Command::Qed(eqn, l, r)
            }
        };
        proof { proof::whole_command(proof::command(command), self.rest()); }
        Ok(command)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(s: &str) -> Vec<bool> {
        s.chars()
            .filter(|c| !c.is_whitespace())
            .map(|c| c == '1')
            .collect()
    }

    fn index(s: &str) -> Result<u32> {
        let bits = bits(s);
        let mut r = Reader { bits: bits.as_slice(), pos: 0 };
        let n = r.index()?;
        assert_eq!(r.pos, bits.len(), "index must use every bit");
        Ok(n)
    }

    /// The numeral table in “Binary format”, with each numeral bit preceded by `1`.
    #[test]
    fn numerals() {
        let codes = [
            "0",
            "11 0",
            "10 11 0",
            "11 11 0",
            "10 10 11 0",
            "11 10 11 0",
            "10 11 11 0",
            "11 11 11 0",
        ];
        for (n, code) in codes.iter().enumerate() {
            assert_eq!(index(code), Ok(n as u32));
        }
    }

    #[test]
    fn trailing_zero_index_is_rejected() {
        assert!(index("10 0").is_err());
        assert!(index("11 10 0").is_err());
    }

    #[test]
    fn padding() {
        // Byte literals are written most significant bit first, so they read backwards.
        assert_eq!(unpad(&[0b0000_0001]), Ok(vec![]));
        assert_eq!(unpad(&[0b0001_0110]), Ok(bits("0110")));
        assert_eq!(unpad(&[0b1000_0000]), Ok(bits("0000000")));
        assert_eq!(unpad(&[0b1111_1111, 0b0000_0010]), Ok(bits("11111111 0")));
        assert!(unpad(&[]).is_err());
        assert!(
            unpad(&[0b0000_0001, 0]).is_err(),
            "padding longer than a byte"
        );
    }

    #[test]
    fn empty_path_is_rejected() {
        // `rewrite e B`, then the same without the B.
        let one_letter = [Command::Rewrite(Fact::Term(Term::e()), vec![Step::B], None)];
        assert_eq!(decode(&bits("01 0 00 11 00 1")).as_deref(), Ok(&one_letter[..]));
        assert_eq!(decode(&bits("01 0 00 00 1")), Err("empty path".into()));
    }

    #[test]
    fn truncated_program_is_rejected() {
        assert!(decode(&bits("00 00 00")).is_err());
        assert!(decode(&bits("0")).is_err());
        // Truncate a literal at either half of its tag, or before its bit.
        for tail in ["", "0", "01", "01 1", "01 1 01"] {
            let input = bits(&format!("00 00 00 {tail}"));
            assert_eq!(decode(&input), Err(truncated()));
        }
    }
}
