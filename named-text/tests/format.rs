//! The formatter: what it keeps, and what the result looks like.

mod model;

use bloop_named_text::{format, parse};
use model::Rng;

fn formatted(text: &str) -> String {
    format(text.as_bytes()).unwrap_or_else(|e| panic!("{e}:\n{text}"))
}

/// The comments in a text, and its words without parentheses and dots. Those can change:
/// `0.(1.v0)` is `01.v0`.
fn kept(text: &str) -> (Vec<&str>, Vec<String>) {
    let comments = text.lines().filter_map(|line| line.find('#').map(|i| line[i..].trim_end()));
    let code: String = text.lines().map(|line| line.split('#').next().unwrap().to_owned() + " ").collect();
    let mut words: Vec<String> = Vec::new();
    let mut bits = String::new();
    for word in code.replace(['(', ')'], " ").split_whitespace() {
        let count = word.bytes().take_while(|c| b"01".contains(c)).count();
        bits += &word[..count];
        let rest = word[count..].strip_prefix('.').filter(|_| count > 0).unwrap_or(&word[count..]);
        if count > 0 && rest.is_empty() && word.ends_with('.') {
            continue;
        }
        let name = if rest.is_empty() || rest == "e" && !bits.is_empty() { "" } else { rest };
        words.push(format!("{}|{name}", std::mem::take(&mut bits)));
    }
    (comments.collect(), words)
}

#[test]
fn it_keeps_the_program_and_the_comments() {
    let mut rng = Rng(0xf0);
    for n in 0..400 {
        let tokens = rng.named(1 + n % 9).write().0;
        let text = rng.laid_out(&tokens);
        let result = formatted(&text);
        assert_eq!(parse(result.as_bytes()), parse(text.as_bytes()));
        assert_eq!(kept(&result), kept(&text), "from:\n{text}\nto:\n{result}");
        // Doing it again changes nothing.
        assert_eq!(formatted(&result), result, "from:\n{text}");
        assert!(!result.contains("\n\n\n") && !result.starts_with('\n'));
        assert!(result.is_empty() || result.ends_with('\n'));
        for line in result.lines() {
            assert!(!line.ends_with(' '), "{line:?}");
            let code = line.split("  #").next().unwrap().trim_start();
            assert!(line.len() - line.trim_start().len() + code.len() <= 80 || !code.contains(' ')
                || code.starts_with('#') || !code.starts_with('('), "{line}");
        }
    }
}

#[track_caller]
fn becomes(text: &str, result: &str) {
    assert_eq!(formatted(text), result);
    assert_eq!(formatted(result), result);
}

#[test]
fn the_example_is_fine_already() {
    let example = include_str!("examples/append_associative.txt");
    assert_eq!(formatted(example), example);
}

#[test]
fn spacing_and_parentheses() {
    becomes("define f.a\n  v1 0.f.a v0 v1\n\t1.(f.a v0\tv1)", "define f.a v1 0.(f.a v0 v1) 1.(f.a v0 v1)\n");
    becomes("define f.a e e e define f.b(f.a(f.a e e)e)f.a e e 0.( f.a e e )", "define f.a e e e\ndefine f.b (f.a (f.a e e) e) (f.a e e) 0.(f.a e e)\n");
    becomes("", "");
    becomes("\n\n # only this \n\n\n", "# only this\n");
}

#[test]
fn blank_lines_stay_but_not_more_than_one() {
    let define = "define f.a e e e";
    becomes(
        &format!("\n{define}\nqed f.a@e e e\n\n\n\n# one\n\n# two\n# three\n\nqed f.a@0 e e\n\n\n# end"),
        &format!("{define}\nqed f.a@e e e\n\n# one\n\n# two\n# three\n\nqed f.a@0 e e\n\n# end\n"),
    );
}

#[test]
fn long_commands() {
    let long = |n: usize| format!("f.{}", "a".repeat(n));
    let text = format!("define {0} v1 ({0} v0 v1) ({0} v0 v1)", long(20));
    becomes(&text, &format!("define {0}\n  v1\n  ({0} v0 v1)\n  ({0} v0 v1)\n", long(20)));
    // A call that doesn't fit is broken up, and the others aren't.
    let (wide, wider) = (long(60), long(74));
    becomes(
        &format!("define {wider} e e e define {wide} e e e rewrite t.x {wider} {wide} {wide} v1 v2 v3 e SAB {wide}@0"),
        &format!(
            "define {wider}\n  e\n  e\n  e\ndefine {wide} e e e\nrewrite t.x\n  {wider}\n    {wide}\n      \
            ({wide} v1 v2)\n      v3\n    e\n  SAB {wide}@0\n",
        ),
    );
}

#[test]
fn comments_stay_where_they_are() {
    becomes(
        "define f.a e e e # one\n # two\nqed f.a@e # three\ne\n# four\nf.a v0 # five\nv1 # six",
        "define f.a e e e  # one\n# two\nqed f.a@e  # three\n  e\n  # four\n  f.a\n    v0  # five\n    v1  # six\n",
    );
    // At the end of a term, one doesn't break it up.
    becomes("define f.a e e e qed f.a@e f.a v0 v1 # x\nf.a f.a v0 v1 v2 # y",
        "define f.a e e e\nqed f.a@e\n  (f.a v0 v1)  # x\n  (f.a (f.a v0 v1) v2)  # y\n");
}

#[test]
fn a_very_deep_term() {
    let deep = "f.a ".repeat(3000) + "e" + &" v0".repeat(3000);
    let text = format!("define f.a e e e define f.b {deep} e e");
    let result = formatted(&text);
    assert_eq!(parse(result.as_bytes()), parse(text.as_bytes()));
}

#[test]
fn what_is_not_valid_is_left_alone() {
    assert!(format(b"define f.a e e").unwrap_err().contains("ends before"));
    assert!(format(b"define f.a e e e # \xff").is_err());
}
