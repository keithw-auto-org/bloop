//! The rules of named text, one by one, and what is said about a mistake.

use bloop::{Command, check_commands};
use bloop_named_text::{check, parse, to_text, verify};

const ASSOCIATIVE: &str = include_str!("examples/append_associative.txt");

/// Whether two texts are for the same Bloop program.
#[track_caller]
fn same(a: &str, b: &str) {
    assert_eq!(parse(a.as_bytes()).unwrap(), parse(b.as_bytes()).unwrap());
}

/// A text that isn't valid, and part of what is said about it.
#[track_caller]
fn refused(text: impl AsRef<[u8]>, why: &str) {
    let error = parse(text.as_ref()).unwrap_err();
    assert!(error.contains(why), "{error}");
}

#[test]
fn the_example() {
    check(ASSOCIATIVE.as_bytes()).unwrap();
    // It's the same program as in raw text.
    let raw = include_str!("../../raw-text/tests/examples/append_associative.txt");
    let program = bloop_raw_text::parse(raw).unwrap();
    assert_eq!(parse(ASSOCIATIVE.as_bytes()).unwrap(), program);
    // Without its proof, and proved by the program with it.
    let claims = "define f.join v1 0.f.join v0 v1 1.f.join v0 v1
        rewrite t.something e B # This has nothing to do with it.
        qed t.something (f.join (f.join v0 v1) v2) (f.join v0 (f.join v1 v2))";
    assert_eq!(verify(claims.as_bytes(), program.clone()), Ok(1));
    assert!(check(claims.as_bytes()).is_err());
    let wrong = claims.replace("v1 v2))", "v2 v1))");
    assert!(verify(wrong.as_bytes(), program.clone()).is_err());
    // With default names, it's the same program again.
    same(&to_text(&program).unwrap(), ASSOCIATIVE);
}

#[test]
fn spacing_and_comments() {
    let text = "define f.x v1 0.v0 e\n";
    for other in [
        "define f.x v1 0.v0 e", "define\n\n  f.x\tv1\n0.v0 e", "# define\ndefine f.x v1 0.v0 e #",
        "define f.x#comment\nv1 0.v0 e", "\n\n# (((\n#\tf.y ~!@$\ndefine f.x v1 0.v0 e\n\n\n",
    ] {
        same(text, other);
    }
    same("", "# nothing\n");
    // Only plain ASCII, in comments too, so that nothing can hide there.
    for hidden in ["é", "\u{202e}", "\r", "\0", "\x1b", "\u{2028}"] {
        refused(format!("define f.x v1 0.v0 e # {hidden} is hidden\n"), "line 1");
        refused(format!("define f.x{hidden} v1 0.v0 e\n"), "");
    }
    // Every byte there is, in a comment and in a word.
    for byte in 0..=u8::MAX {
        let in_comment = [b"define f.x v1 0.v0 e # ", &[byte][..], b"\n"].concat();
        if matches!(byte, b' '..=b'~' | b'\t' | b'\n') {
            assert!(parse(&in_comment).is_ok(), "{byte:#x} is fine in a comment");
        } else {
            refused(in_comment, "line 1");
            refused([b"define f.x", &[byte][..], b" v1 0.v0 e\n"].concat(), "line 1");
        }
    }
}

#[test]
fn parentheses() {
    let text = "define f.a v1 0.f.a v0 v1 01.v1 define f.b e v0 f.a f.a 0.v0 v1 e";
    for other in [
        "define f.a v1 0.(f.a v0 v1) 01.v1 define f.b e v0 (f.a (f.a 0.v0 v1) e)",
        "define f.a v1 0.f.a v0 v1 01.v1 define f.b e v0 f.a (f.a 0.v0 v1) e",
        "define f.a v1 0. ( f.a v0 v1 )01.v1 define f.b e v0(f.a f.a 0.v0 v1 e)",
    ] {
        same(text, other);
    }
    // They have to be around exactly one call, and only once.
    for (wrong, why) in [
        ("define f.a v1 0.(f.a v0) v1 v1", "\")\""),
        ("define f.a v1 0.(f.a v0 v1 v1) v1", "\"v1\""),
        ("define f.a v1 0.((f.a v0 v1)) v1", "\"(\""),
        ("define f.a v1 0.(f.a v0 v1 v1", "\"v1\""),
        ("define f.a v1 0.f.a v0 v1) v1", "\")\""),
        ("define (f.a) v1 v1 v1", "\"(\""),
        ("define f.a () v1 v1 v1", "\")\""),
        ("(define f.a v1 v1 v1)", "\"(\""),
        ("define f.a v1 v1 (f.a v0 v0", "ends before"),
        // Not around other terms, which are clear without them.
        ("define f.a (v1) v1 v1", "\"v1\""),
        ("define f.a (0.v1) v1 v1", "\"0.v1\""),
        ("define f.a (0.f.a v0 v1) v1 v1", "\"0.f.a\""),
        ("define f.a (e) v1 v1", "\"e\""),
        // And these would be misleading: they aren't around a call at all.
        ("define (f.a v1 v1) v1", "\"(\""),
        ("define f.a e e e rewrite t.b f.a e e B induct t.c (f.a v0 v0) t.b t.b t.b", "\"(\""),
    ] {
        refused(wrong, why);
    }
}

#[test]
fn names() {
    // A function and a theorem can have the same name, and one can look like anything.
    let text = "define f.define e e e rewrite t.define f.define e e B rewrite t.0 t.define B f.define@e
        rewrite t.f.x!\"'*+,-./:;<=>?[]^_`{|}~ t.0 B t.define qed t.0 e e";
    assert_eq!(parse(text.as_bytes()).unwrap().len(), 5);
    // The number of a default name says nothing about which one it is.
    same("define f.1 e e e define f.0 f.1 e e e e", "define f.a e e e define f.b f.a e e e e");
    for (wrong, why) in [
        ("define f.a e e e define f.a e e e", "\"f.a\" is the name of something else"),
        ("rewrite t.a e B rewrite t.a e B", "\"t.a\" is the name of something else"),
        ("define f. e e e", "\"f.\" can't be a name"),
        ("define a e e e", "\"a\""),
        ("define t.a e e e", "\"t.a\""),
        ("rewrite f.a e B", "\"f.a\""),
        ("rewrite e B", "\"e\""),
        ("define f.a@b e e e", "\"f.a@b\" can't be a name"),
        ("define f.a e e e rewrite t.b f.c e e B", "\"f.c\" isn't the name of anything"),
        ("rewrite t.b 0.f.x e e B", "\"0.f.x\" isn't the name"),
        ("rewrite t.b t.a B", "\"t.a\" isn't the name of anything"),
        ("define f.a e e e qed f.a e e", "\"f.a\""),
        ("define f.a e e e qed f.a@2 e e", "\"f.a@2\""),
    ] {
        refused(wrong, why);
    }
    // Using one before it's defined is written right, but the checker doesn't accept it.
    let early = parse(b"define f.a f.b e e e e define f.b e e e").unwrap();
    assert!(check_commands(early).is_err());
}

#[test]
fn words() {
    for (wrong, why) in [
        ("define f.a v00 e e", "\"v00\""), ("define f.a v4294967296 e e", "\"v4294967296\" has a number that is too large"),
        ("define f.a 2 e e", "\"2\""), ("define f.a 0.e e e", "\"0.e\""), ("define f.a 0.1 e e", ""),
        ("define f.a x e e", "\"x\""), ("defines f.a e e e", "\"defines\""), ("Define f.a e e e", "\"Define\""),
        ("rewrite t.a e C", ""), ("rewrite t.a e", "ends before"), ("define", "ends before"),
        ("define f.a e e", "ends before"), ("define f.a e e e e", "\"e\""),
    ] {
        refused(wrong, why);
    }
    // The line, in a longer text.
    let text = ASSOCIATIVE.replace("(f.append v0 (f.append v1 v2))", "(f.append v0 (f.apend v1 v2))");
    refused(text, "line 14: \"f.apend\" isn't the name of anything");
}

#[test]
fn default_names() {
    let program = bloop_raw_text::parse(include_str!("../../raw-text/tests/examples/reverse_twice.txt")).unwrap();
    let text = to_text(&program).unwrap();
    assert!(text.starts_with("define f.0 v1 f.0 v0 0.v1 f.0 v0 1.v1 define f.1 "), "{text}");
    assert_eq!(parse(text.as_bytes()).unwrap(), program);
    // There is no text for what doesn't exist.
    let unknown = |program: &str| to_text(&bloop_raw_text::parse(program).unwrap()).unwrap_err();
    assert!(unknown("define f1 e e e e\n").contains("doesn't have"));
    assert!(unknown("qed t4294967295 e e\n").contains("doesn't have"));
    let empty: [Command; 0] = [];
    assert_eq!(to_text(&empty).unwrap(), "");
}
