//! Runs Verus on the specification and on the `bloop` crate.
//!
//! This needs the `verus` command, in the version that `verus-version` says (see
//! `README.md`), and fails without it.

use std::{fs, path::Path, process::Command};

/// The version that the proofs were made with. Another may well reject them.
const VERSION: &str = include_str!("../verus-version");

/// Runs Verus from the root of the repository. Gives whether it succeeded, and
/// what it said.
fn verus(args: &[&str]) -> (bool, String) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let output = Command::new("verus")
        // Verus picks its own toolchain, not the one that runs this test.
        .env_remove("RUSTUP_TOOLCHAIN")
        .args(args)
        .current_dir(root)
        .output()
        .unwrap_or_else(|e| panic!("this test needs Verus {}: {e}", VERSION.trim()));
    let text = [output.stdout, output.stderr].concat();
    (output.status.success(), String::from_utf8_lossy(&text).into_owned())
}

#[test]
fn verus_accepts_the_proofs() {
    let (_, version) = verus(&["--version"]);
    assert!(version.contains(VERSION.trim()), "the proofs are for {VERSION}, not\n{version}");
    let krate = ["--crate-type=lib", "--crate-name=bloop", "--edition=2024", "bloop/src/lib.rs"];
    for args in [&["--no-cheating", "spec/main.rs"][..], &krate] {
        let (accepted, output) = verus(args);
        assert!(accepted && output.contains(" 0 errors"), "verus {args:?}:\n{output}");
        // A run that verifies nothing isn't what is wanted either.
        assert!(!output.contains(" 0 verified"), "verus {args:?}:\n{output}");
    }
}

/// `--no-cheating` refuses derived code too, so the crate can't use that.
///
/// Some code isn't checked, and is marked `external_body`. That is fine as long as
/// it promises nothing, because then nothing is proved with it.
#[test]
fn the_proofs_assume_nothing() {
    let mut unchecked = Vec::new();
    for file in fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../bloop/src")).unwrap() {
        let path = file.unwrap().path();
        let Ok(text) = fs::read_to_string(&path) else { continue }; // a directory
        for cheat in ["assume(", "admit(", "assume_specification", "verifier::external]"] {
            assert!(!text.contains(cheat), "{cheat} in {path:?}");
        }
        for (i, _) in text.match_indices("#[verifier::external_body]") {
            // What it is, up to its body or its end.
            // Those are at the end of a line, unlike the `;` in a type like `[Id; 2]`.
            let end = text[i..].find("{\n").into_iter().chain(text[i..].find(";\n")).min();
            let item = &text[i..i + end.unwrap()];
            for promise in ["ensures", "requires", "proof fn", "spec fn"] {
                assert!(!item.contains(promise), "a promise that isn't checked: {item}");
            }
            let name = item.trim_end().lines().map(str::trim).find(|line| !line.starts_with("#[")).unwrap();
            unchecked.push(name.to_string());
        }
    }
    unchecked.sort();
    assert_eq!(unchecked, [
        // Hash tables, whose answers are checked: a `Finder` in `store.rs` and one
        // in `table.rs`, a `LinkFinder`, and a `CallFinder`.
        "fn add(&mut self, key: &(Id, Id), keys: &Vec<(Id, Id)>)",
        // The text of an error message.
        "fn at_command(i: usize, why: String) -> String",
        // Whether leaps may help, which only affects speed.
        "fn calls_itself_once(store: &Store, n: u32, steps: [Id; 2]) -> bool",
        "fn clear(&mut self)",
        "fn clear(&mut self)",
        "fn clear(&mut self)",
        "fn find(&self, key: &(Id, Id), keys: &Vec<(Id, Id)>) -> Option<u32>",
        "fn find<K: Key>(&self, key: &K, keys: &Vec<K>) -> Option<u32>",
        "fn find_or_add(&mut self, call: &Call, known: &Vec<Known>) -> Option<u32>",
        "fn find_or_add(&mut self, shape: &Shape, entries: &Vec<Entry>) -> Option<u32>",
        "fn find_or_add<K: Key>(&mut self, key: &K, keys: &Vec<K>) -> Option<u32>",
        // Whether to collect terms now.
        "fn is_large(store: &Store, kept: usize) -> bool",
        // This stops the program.
        "fn lost_a_term() -> !",
        "fn new() -> CallFinder",
        "fn new() -> Finder",
        "fn new() -> Finder",
        "fn new() -> LinkFinder",
        // Which theorems to forget, and which terms to keep. If these were wrong,
        // a later command would fail, or the program would stop.
        "fn no_longer_cited(commands: &Vec<Command>) -> Vec<Vec<u32>>",
        "fn no_such_claim(i: usize) -> String", // The text of an error message.
        "fn roots(defs: &Vec<Def>, theorems: &Vec<Option<(Id, Id)>>, memo: &Memo) -> Vec<Id>",
        // Whether a leap would repeat work, and whether an argument may be
        // evaluated early. These only affect speed too.
        "fn shares_nothing(store: &Store, t: Id) -> bool",
        "fn strict(store: &Store, n: u32, bodies: [Id; 3]) -> [bool; 2]",
        // This stops the program.
        "fn too_many_terms() -> !",
        // The text of an error message.
        "pub(crate) fn error(why: &str) -> String",
        "struct CallFinder(Index)",
        "struct Finder(Index)",
        "struct Finder(Index)",
        "struct LinkFinder(Index)",
    ]);
}
