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
            let item = text[i..].split(['{', ';']).next().unwrap();
            for promise in ["ensures", "requires", "proof fn", "spec fn"] {
                assert!(!item.contains(promise), "a promise that isn't checked: {item}");
            }
            let name = item.lines().map(str::trim).find(|line| !line.starts_with("#[")).unwrap();
            unchecked.push(name.to_string());
        }
    }
    unchecked.sort();
    assert_eq!(unchecked, [
        // Hash tables, whose answers are checked: a `Finder` in `store.rs` and one
        // in `table.rs`, and a `LinkFinder`.
        "fn add(&mut self, key: &(Id, Id), keys: &Vec<(Id, Id)>)",
        "fn clear(&mut self)",
        "fn clear(&mut self)",
        // The text of an error message.
        "fn error(why: &str) -> String",
        "fn find(&self, key: &(Id, Id), keys: &Vec<(Id, Id)>) -> Option<u32>",
        "fn find<K: Key>(&self, key: &K, keys: &Vec<K>) -> Option<u32>",
        "fn find_or_add(&mut self, shape: &Shape, entries: &Vec<Entry>) -> Option<u32>",
        "fn find_or_add<K: Key>(&mut self, key: &K, keys: &Vec<K>) -> Option<u32>",
        // Leaps. Nothing is proved with them yet.
        "fn limit_leaps(leaps: &mut Leaps)",
        "fn new() -> Finder",
        "fn new() -> LinkFinder",
        // This stops the program.
        "fn too_many_terms() -> !",
        "fn update_leaps(leaps: &mut Leaps, moved: &Moved)",
        "pub struct ExLeaps(Leaps)",
        "struct Finder(Index)",
        "struct Finder(Index)",
        "struct LinkFinder(Index)",
    ]);
}
