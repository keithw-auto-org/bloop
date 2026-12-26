//! Looks for Verus, so that the test that needs it shows as ignored without it.

use std::{env, process::Command};

fn main() {
    // There is no such file, so this looks again every time.
    println!("cargo::rerun-if-changed=always");
    println!("cargo::rerun-if-env-changed=REQUIRE_VERUS");
    let version = include_str!("verus-version").trim();
    let command = env::var("VERUS").unwrap_or("verus".into());
    let mut verus = Command::new(&command);
    // Cargo's own variables would confuse the toolchain that Verus uses.
    env::vars().map(|(name, _)| name).filter(|name| name.starts_with("CARGO")).for_each(|name| {
        verus.env_remove(name);
    });
    let output = verus.env_remove("RUSTUP_TOOLCHAIN").env_remove("RUSTC").arg("--version").output();
    let found = output.is_ok_and(|output| String::from_utf8_lossy(&output.stdout).contains(version));
    // If Verus is required, the test runs, and fails.
    if !found && env::var_os("REQUIRE_VERUS").is_none() {
        println!("cargo::rustc-cfg=no_verus");
    }
}
