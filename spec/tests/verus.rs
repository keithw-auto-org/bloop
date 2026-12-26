//! Runs Verus on the specification and on the `bloop` crate.
//!
//! This needs the version of Verus in `verus-version` (see `README.md`). Without
//! it, the test is ignored, unless `REQUIRE_VERUS` is set, as it is in CI. `VERUS`
//! can say where the command is.

use std::{env, fs, io, path::Path, process::Command};

/// The version that the proofs were made with. Another may well reject them.
const VERSION: &str = include_str!("../verus-version");

fn verus(verus: &str, args: &[&str]) -> io::Result<(bool, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    // Cargo's own variables would confuse the toolchain that Verus uses.
    let cargo = env::vars().map(|(name, _)| name).filter(|name| name.starts_with("CARGO"));
    let mut command = Command::new(verus);
    cargo.chain(["RUSTUP_TOOLCHAIN".into(), "RUSTC".into()]).for_each(|name| {
        command.env_remove(name);
    });
    let output = command.args(args).current_dir(root).output()?;
    let text = [output.stdout, output.stderr].concat();
    Ok((output.status.success(), String::from_utf8_lossy(&text).into_owned()))
}

#[test]
#[cfg_attr(no_verus, ignore = "the right version of Verus isn't installed")]
fn verus_accepts_the_proofs() {
    let command = env::var("VERUS").unwrap_or("verus".into());
    let (_, version) = verus(&command, &["--version"])
        .unwrap_or_else(|e| panic!("can't run {command}: {e}"));
    assert!(version.contains(VERSION.trim()), "the proofs are for {VERSION}, not\n{version}");
    let krate = ["--crate-type=lib", "--crate-name=bloop", "--edition=2024", "bloop/src/lib.rs"];
    for args in [&["--no-cheating", "spec/main.rs"][..], &krate] {
        let (accepted, output) = verus(&command, args).unwrap();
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
        // Hash tables, whose answers the store checks: `LinkFinder` and `Finder`.
        "fn add(&mut self, key: &(Id, Id), keys: &Vec<(Id, Id)>)",
        "fn clear(&mut self)",
        // The text of an error message.
        "fn error(why: &str) -> String",
        "fn find(&self, key: &(Id, Id), keys: &Vec<(Id, Id)>) -> Option<u32>",
        "fn find_or_add(&mut self, shape: &Shape, entries: &Vec<Entry>) -> Option<u32>",
        "fn new() -> LinkFinder",
        // This stops the program.
        "fn too_many_terms() -> !",
        "struct Finder(Index)",
        "struct LinkFinder(Index)",
    ]);
}
