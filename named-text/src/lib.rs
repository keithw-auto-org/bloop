//! Named text: Bloop programs as people write them, with names, comments, free spacing,
//! and parentheses around terms.
//!
//! It's a layer on Bloop, like raw text. `lib/layer.md` says what a person has to know
//! about it. The functions are written in Bloop, and the build script generates them.

mod format;
pub mod symbols;

use bloop::{Command, Layer, Runner, Wrong};
use functions::{
    NAMED_CANONICALIZE, NAMED_LIFT, NAMED_LOWER, NAMED_PARSE, NAMED_PRINT, NAMED_TOKENIZE,
    NAMED_WELL_FORMED,
};

/// The functions that this layer defines, by number.
pub mod functions {
    include!(concat!(env!("OUT_DIR"), "/functions.rs"));
}

/// The definitions of all the layer's functions. Those of raw text come first, since this
/// uses some of them.
pub fn definitions() -> Vec<Command> {
    let packed = include_bytes!(concat!(env!("OUT_DIR"), "/layer.bin"));
    bloop::decode_bytes(packed).expect("the generated definitions are well-formed")
}

/// Which of those are the layer's functions.
pub const LAYER: Layer = Layer {
    tokenize: NAMED_TOKENIZE,
    print: NAMED_PRINT,
    parse: NAMED_PARSE,
    well_formed: NAMED_WELL_FORMED,
    lower: NAMED_LOWER,
    canonicalize: NAMED_CANONICALIZE,
    lift: NAMED_LIFT,
};

/// Reads named text, and gives the Bloop program that it stands for. That isn't checked.
pub fn parse(text: &[u8]) -> Result<Vec<Command>, String> {
    let mut bloop = Runner::new(&definitions())?;
    let read = bloop::read_text(&mut bloop, LAYER, text);
    read.map(|(_, program)| program).map_err(|wrong| explain(text, wrong))
}

/// Checks named text that has its own proof.
pub fn check(text: &[u8]) -> Result<(), String> {
    bloop::check_commands(parse(text)?)
}

/// Checks that a program proves everything that named text states, and gives the number of
/// statements.
pub fn verify(text: &[u8], proof: Vec<Command>) -> Result<usize, String> {
    let program = parse(text)?;
    bloop::check_claims(&program, proof)?;
    Ok(program.iter().filter(|command| matches!(command, Command::Qed(..))).count())
}

/// A Bloop program as named text with default names, all on one line.
pub fn to_text(program: &[Command]) -> Result<String, String> {
    let mut bloop = Runner::new(&definitions())?;
    let named = bloop.call(NAMED_LIFT, bloop::encode(program))?;
    if bloop.call(NAMED_WELL_FORMED, named.clone())?.is_empty() {
        return Err("this uses a function or theorem that it doesn't have".into());
    }
    let text = bits_text(&bloop.call(NAMED_PRINT, named)?);
    String::from_utf8(text).map_err(|e| e.to_string())
}

/// The same text, laid out nicely. It has the same names and comments, and is for the same
/// Bloop program. This makes sure of that, and gives an error otherwise.
pub fn format(text: &[u8]) -> Result<String, String> {
    let program = parse(text)?;
    let text = std::str::from_utf8(text).map_err(|e| e.to_string())?;
    let result = format::layout(text);
    if parse(result.as_bytes()).as_ref() != Ok(&program) {
        return Err("the formatter would change what this says, so it's left alone".into());
    }
    Ok(result)
}

/// How much work it is to read a text, for each of the layer's functions, and which
/// functions do most of it. This counts steps, which are the same every time.
pub fn profile(text: &[u8]) -> Result<String, String> {
    let mut report = String::new();
    let mut call = |name: &str, f: u32, x: &[bool]| -> Result<Vec<bool>, String> {
        let mut bloop = Runner::new(&definitions())?;
        let before = bloop.work();
        let value = bloop.call(f, x.to_vec())?;
        let after = bloop.work();
        let steps = |n: usize| after.steps[n] - before.steps.get(n).copied().unwrap_or(0);
        let mut most: Vec<(u64, usize)> = (0..after.steps.len()).map(|n| (steps(n), n)).collect();
        most.sort_by(|a, b| b.cmp(a));
        let all: u64 = most.iter().map(|(steps, _)| steps).sum();
        let stored = after.stored - before.stored;
        report += &format!("{name}: {all} steps, {stored} parts of terms stored\n");
        for (steps, n) in most.into_iter().take(5).filter(|(steps, _)| *steps > 0) {
            report += &format!("  {steps:>12}  {}\n", name_of(n as u32));
        }
        Ok(value)
    };
    let tokens = call("tokenize", NAMED_TOKENIZE, &text_bits(text))?;
    let program = call("parse", NAMED_PARSE, &tokens)?;
    call("print", NAMED_PRINT, &program)?;
    call("well_formed", NAMED_WELL_FORMED, &program)?;
    call("lower", NAMED_LOWER, &program)?;
    Ok(report)
}

/// What a function is, for people. Many don't have a name, but come before one that does,
/// and are for that.
fn name_of(f: u32) -> String {
    let own = bloop_raw_text::definitions().len() as u32;
    match functions::NAMED.iter().find(|(_, n)| *n >= f) {
        _ if f < own => format!("f{f}, of raw text"),
        Some((name, n)) if *n == f => format!("f{f}, {name}"),
        Some((name, _)) => format!("f{f}, a part of {name}"),
        None => format!("f{f}"),
    }
}

/// What is wrong with a text, for people. `read_text` only says that something is. This
/// compares the text's words with those of the program that the parser took it for.
pub fn explain(text: &[u8], wrong: Wrong) -> String {
    match wrong {
        Wrong::Text => first_mistake(text).unwrap_or_else(|why| why),
        Wrong::Lowered => "this stands for something that isn't a Bloop program".into(),
        Wrong::Other(why) => why,
    }
}

fn first_mistake(text: &[u8]) -> Result<String, String> {
    let mut bloop = Runner::new(&definitions())?;
    let tokens = bloop.call(NAMED_TOKENIZE, text_bits(text))?;
    let program = bloop.call(NAMED_PARSE, tokens.clone())?;
    let [tokens, printed] = [tokens, bloop.call(NAMED_PRINT, program)?].map(|bits| bits_text(&bits));
    let words = |tokens: &[u8]| -> Vec<Vec<u8>> {
        let words = tokens.split(|&c| c == b' ').filter(|word| !word.is_empty());
        words.map(|word| word.to_vec()).collect()
    };
    let (given, printed) = (words(&tokens), words(&printed));
    let same = given.iter().zip(&printed).take_while(|(a, b)| a == b).count();
    let is_at = |n: usize, what: &str| {
        let line = 1 + text[..start_of_word(text, n)].iter().filter(|&&c| c == b'\n').count();
        format!("line {line}: {:?} {what}", String::from_utf8_lossy(&given[n]))
    };
    // A name that wasn't given to anything makes the parser guess, so that it's wrong there.
    let wrong = wrong_name(&given).filter(|(n, _)| *n <= same);
    if let Some((n, what)) = wrong {
        Ok(is_at(n, what))
    } else if same < given.len() {
        Ok(is_at(same, "can't be here"))
    } else if let Some(n) = given.iter().position(|word| has_large_number(word)) {
        Ok(is_at(n, "has a number that is too large"))
    } else {
        // All words are fine, so some are missing.
        Ok("the text ends before its last command does".into())
    }
}

/// Whether a word is a variable, maybe after some bits, whose number doesn't fit into 32 bits.
fn has_large_number(word: &[u8]) -> bool {
    let bits = word.iter().take_while(|c| b"01".contains(c)).count();
    let rest = if bits > 0 { word[bits..].strip_prefix(b".") } else { Some(word) };
    let digits = rest.and_then(|rest| rest.strip_prefix(b"v"));
    let digits = digits.and_then(|digits| std::str::from_utf8(digits).ok());
    digits.is_some_and(|d| d.bytes().all(|c| c.is_ascii_digit()) && d.parse::<u32>().is_err())
}

/// The first word with a wrong name in a text whose words are all where they can be, and
/// what is wrong.
fn wrong_name(words: &[Vec<u8>]) -> Option<(usize, &'static str)> {
    let is_given = |n: usize| {
        n > 0 && [&b"define"[..], b"rewrite", b"induct"].contains(&&words[n - 1][..])
    };
    let mut given: Vec<&[u8]> = Vec::new();
    for (n, word) in words.iter().enumerate().filter(|(n, _)| is_given(*n)) {
        if given.contains(&&word[..]) {
            return Some((n, "is the name of something else already"));
        }
        let kind: &[u8] = if words[n - 1] == b"define" { b"f." } else { b"t." };
        if !word.starts_with(kind) {
            return Some((n, "can't be a name here"));
        }
        if word.len() < 3 || word.iter().any(|c| !c.is_ascii_graphic() || b"()#@".contains(c)) {
            return Some((n, "can't be a name"));
        }
        given.push(word);
    }
    let is_unknown = |(n, word): (usize, &Vec<u8>)| {
        // A name can have bits before it, and what equation of a function it is after it.
        let bits = word.iter().take_while(|c| b"01".contains(c)).count();
        let name = if bits > 0 { &word[(bits + 1).min(word.len())..] } else { &word[..] };
        let name = name.split(|&c| c == b'@').next().unwrap_or(name);
        let is_name = name.starts_with(b"f.") || name.starts_with(b"t.");
        (is_name && !is_given(n) && !given.contains(&name)).then_some(n)
    };
    words.iter().enumerate().find_map(is_unknown).map(|n| (n, "isn't the name of anything"))
}

/// Where the word with this number starts, for a message. This goes over the text like
/// `tokenize` does, but nothing depends on it.
fn start_of_word(text: &[u8], number: usize) -> usize {
    let (mut count, mut in_word, mut in_comment) = (0, false, false);
    for (i, &c) in text.iter().enumerate() {
        in_comment = in_comment && c != b'\n' && (c == b'\t' || (b' '..=b'~').contains(&c));
        if in_comment || c == b'#' || c.is_ascii_whitespace() && c != b'\r' {
            in_comment |= c == b'#';
            in_word = false;
            continue;
        }
        let is_parenthesis = b"()".contains(&c);
        if !in_word || is_parenthesis {
            if count == number {
                return i;
            }
            count += 1;
        }
        in_word = !is_parenthesis;
    }
    text.len()
}

fn text_bits(text: &[u8]) -> Vec<bool> {
    text.iter().flat_map(|&byte| (0..8).map(move |i| byte >> i & 1 == 1)).collect()
}

fn bits_text(bits: &[bool]) -> Vec<u8> {
    let byte = |bits: &[bool]| bits.iter().rev().fold(0, |n, &b| n << 1 | u8::from(b));
    bits.chunks(8).map(byte).collect()
}
