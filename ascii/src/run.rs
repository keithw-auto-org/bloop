//! Text as bits, and back. The build script includes this too, to have the
//! printer print its own definitions.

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
