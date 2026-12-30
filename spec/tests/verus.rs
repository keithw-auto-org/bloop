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

/// Every source file of the crate.
fn sources() -> Vec<std::path::PathBuf> {
    let mut sources = Vec::new();
    let mut folders = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("../bloop/src")];
    while let Some(folder) = folders.pop() {
        for entry in fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() { folders.push(path) } else { sources.push(path) }
        }
    }
    sources
}

/// `--no-cheating` refuses derived code too, so the crate can't use that.
///
/// Some code isn't checked, and is marked `external_body`. That is fine as long as
/// it promises nothing, because then nothing is proved with it.
#[test]
fn the_proofs_assume_nothing() {
    let mut unchecked = Vec::new();
    for path in sources() {
        let text = fs::read_to_string(&path).unwrap();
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
    // Most of these are hash tables, whose answers are checked: one `Finder` for the store,
    // and one for every `Table`. `Forgotten` and `Wanted` only have to do with how much is
    // remembered, and which leaps are made, and `Steps` counts steps for people. So have `calls_itself_once`, `shares_nothing`,
    // `strict` and `is_large` with speed and memory. If `roots`, `last_uses` or
    // `no_longer_cited` were wrong, a later command would fail, or the program would stop.
    // The others make the text of errors, or stop the program.
    assert_eq!(unchecked, [
        "fn add_all<K: Key>(&mut self, keys: &Vec<K>)",
        "fn at_command(i: usize, why: String) -> String",
        "fn calls_itself_once(store: &Store, n: u32, steps: [Id; 2]) -> bool",
        "fn clear(&mut self)",
        "fn clear(&mut self)",
        "fn count(&self, f: u32)",
        "fn find<K: Key>(&self, key: &K, keys: &Vec<K>) -> Option<u32>",
        "fn find_or_add(&mut self, shape: &Shape, entries: &Vec<Entry>) -> Option<u32>",
        "fn find_or_add<K: Key>(&mut self, key: &K, keys: &Vec<K>) -> Option<u32>",
        "fn has<K: Key>(&self, key: &K) -> bool",
        "fn is_large(store: &Store, kept: usize) -> bool",
        "fn last_uses(commands: &Vec<Command>) -> Vec<u32>",
        "fn last_uses_in<S: Source>(bits: S) -> Vec<u32>",
        "fn lost_a_term() -> !",
        "fn new() -> Finder",
        "fn new() -> Finder",
        "fn new() -> Forgotten",
        "fn new() -> Steps",
        "fn new() -> Wanted",
        "fn no_longer_cited(command: &Command, number: usize, made: usize, last: &Vec<u32>) -> [Option<u32>; 4]",
        "fn no_such_claim(i: usize) -> String",
        "fn roots(defs: &Vec<Def>, theorems: &Vec<Option<(Id, Id)>>, memo: &Memo) -> Vec<Id>",
        "fn see(&mut self, call: &Call) -> u32",
        "fn shares_nothing(store: &Store, t: Id) -> bool",
        "fn strict(store: &Store, n: u32, bodies: [Id; 3]) -> [bool; 2]",
        "fn too_many_terms() -> !",
        "pub(crate) fn error(why: &str) -> String",
        "struct Finder(Index)",
        "struct Finder(Index)",
        "struct Forgotten(Sketch)",
        "struct Steps(RefCell<Vec<u64>>)",
        "struct Wanted(Counts)",
    ]);
}

/// Cargo and Verus have to see the same program. They only differ in where the
/// `verus!` macro is from, and in what the proofs alone need.
#[test]
fn verus_sees_the_code_that_cargo_compiles() {
    for path in sources() {
        let text = fs::read_to_string(&path).unwrap();
        let mut lines = text.lines().map(str::trim).peekable();
        while let Some(line) = lines.next() {
            let next = lines.peek().copied().unwrap_or_default();
            if line.contains("not(verus_only)") {
                // Cargo's own code: only the macro that leaves out the proofs.
                assert_eq!(line, "#[cfg(not(verus_only))]", "{path:?}");
                assert_eq!(next, "use verus_builtin_macros::verus;", "{path:?}");
            } else if line.contains("verus_only") {
                // Verus's own: imports, modules, and what only proofs can use.
                let ghost = ["use ", "#[path", "mod ", "struct Known {", "pub enum Row {", "#[verifier"];
                let ghost = ghost.iter().any(|start| next.starts_with(start));
                assert!(ghost || next.contains("Ghost"), "{path:?}: {line} {next}");
            }
        }
    }
}

/// What other code can call that requires something. Cargo doesn't know about `requires`,
/// so nothing stops it from ignoring that. These only require that a value is `ok`, which
/// is true of all that other code can have: they are made that way, and stay that way
/// whatever happens. Think hard before adding anything else.
const REQUIRE_SOMETHING: [(&str, &str); 10] = [
    ("Checker::normalize", "old(self).ok()"),
    ("Checker::normalize_owned", "old(self).ok()"),
    ("Checker::run", "old(self).ok()"),
    ("ProvedLayer::check", "old(self).ok()"),
    ("ProvedLayer::read", "old(self).ok()"),
    ("ProvedLayer::verify", "old(self).ok()"),
    ("ProvedLayer::verify_bytes", "old(self).ok()"),
    ("Runner::call", "old(self).ok()"),
    ("Runner::is_on_bloop", "self.ok()"),
    ("read_text", "old(runner).ok()"),
];

#[test]
fn what_others_can_call_requires_nothing_they_could_get_wrong() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../bloop/src");
    let lib = fs::read_to_string(folder.join("lib.rs")).unwrap();
    // What the crate offers by name, and the modules that are open as a whole.
    let mut offered: Vec<&str> = Vec::new();
    let mut open = vec!["lib"];
    for line in lib.lines() {
        if let Some(names) = line.strip_prefix("pub use ") {
            assert!(names.ends_with(';'), "this looks at one line: {line}");
            let names = names.split_once("::").unwrap().1;
            offered.extend(names.trim_matches(|c| "{};".contains(c)).split(", "));
        } else if let Some(module) = line.strip_prefix("pub mod ") {
            open.push(module.trim_end_matches(';'));
        }
    }
    let mut found = Vec::new();
    for path in sources() {
        let text = fs::read_to_string(&path).unwrap();
        let module = path.file_stem().unwrap().to_str().unwrap();
        let is_open = open.contains(&module);
        // The modules of the crate's root are known already.
        let is_known = module == "lib" || !text.contains("\npub mod ");
        assert!(!is_open || is_known, "{path:?} has modules of its own");
        let mut of = "";
        let mut lines = text.lines().peekable();
        while let Some(line) = lines.next() {
            if line.starts_with("impl") {
                let name = line.trim_end_matches(" {").rsplit(' ').next().unwrap();
                of = name.split('<').next().unwrap();
            } else if line == "}" {
                of = "";
            }
            let Some(function) = line.trim_start().strip_prefix("pub fn ") else { continue };
            let name = function.split(['(', '<']).next().unwrap();
            if !is_open && !offered.contains(if of.is_empty() { &name } else { &of }) {
                continue;
            }
            // Its contract is up to the line with only a brace, if it has one.
            if line.ends_with('{') {
                continue;
            }
            let mut contract = String::new();
            while let Some(line) = lines.next_if(|line| line.trim() != "{") {
                contract += line;
            }
            let Some((_, required)) = contract.split_once("requires") else { continue };
            let required = required.split("ensures").next().unwrap().trim().trim_end_matches(',');
            let name = if of.is_empty() { name.into() } else { format!("{of}::{name}") };
            found.push((name, required.to_string()));
        }
    }
    found.sort();
    let expected = REQUIRE_SOMETHING.map(|(name, required)| (name.into(), required.into()));
    assert_eq!(found, expected);
}
