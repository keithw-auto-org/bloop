# What Bloop is, formally

This is a definition of Bloop in [Verus](https://github.com/verus-lang/verus),
and a proof that what it accepts is true.

| File | What it has | To believe a Bloop proof |
| --- | --- | --- |
| `language.rs` | Programs, their encoding in bits, and what terms mean | read this |
| `rules.rs` | What each command may add to what is known | not needed |
| `unambiguous.rs` | Proof that no two programs have the same bits | checked |
| `soundness.rs` | Proof that the rules only ever add what is true | checked |
| `main.rs` | The results, and an example | read `proofs_can_be_believed` |

The rules are for whoever writes a checker. Nobody else has to trust them,
because of the proof in `soundness.rs`.

## The result

If some bits are the encoding of a program that follows the rules, then they
encode no other program, and every equation that it states with a `qed` is
true: both sides have the same value, whatever strings the variables are. So no
such program states `e = 0`.

The proof also shows that every function has a value for all strings, since
Verus only accepts definitions like `call` in `language.rs` if they always end.

## The checker in Rust

The `bloop` crate is proved to follow the rules. `check_bytes` in
`bloop/src/check.rs` promises this:

> If it accepts a file, the file holds the encoding of a program that follows
> the rules, and every equation that the program states is true.

`check_claims` in `bloop/src/claims.rs` checks a program against some claims, which
are the functions that they are about, and equations:

> If it accepts the program, every claim is true of the functions that the claims
> themselves define.

So to believe a claim, it's enough to read the claims and `language.rs`. Nothing
about the program has to be read, or the rules.

`verify_source` in `bloop/src/layer.rs` does this for claims written in canonical
ASCII, or in any other layer. It runs the layer's Bloop functions, and gets their
values. If it accepts a program, every claim is true, and the claims are what the
layer's `meaning` gives for the program that its `parse` gives for the source.

That last part has a condition, `joins`, because the source is read a line at a
time: reading it in parts has to give the same as reading it whole. For canonical
ASCII, that is two statements, which the certificates of the `proofs` crate prove
in Bloop. Verus takes them from there, and a test compares the two ways of reading.

A file holds only one program, by `unambiguous.rs`. This is about the code that runs.
The contracts and proofs are part of its source, and nothing of them is left when
it is compiled. `bloop/src/proof.rs` says what each Rust value stands for in terms
of `language.rs`.

| File in `bloop/src` | What is proved |
| --- | --- |
| `decode.rs` | It gives the program that a file holds, and fails only if there is none, or one with an empty path, which the rules never accept |
| `words.rs` | The arithmetic of bits packed in words |
| `store.rs` | Each id stands for one term, and keeps doing so. Following paths, matching, substitution and collection do what the rules say |
| `table.rs` | Remembered results are the ones that were put in |
| `eval.rs`, `leap.rs` | If it finishes, it gives the normal form that the rules ask for |
| `check.rs` | Every command that is accepted is one that the rules allow |
| `claims.rs` | A program that is accepted proves the claims |
| `layer.rs` | Bloop functions are run right, and a source's claims are found by them |

`unfolding.rs` has facts about the rules that justify the evaluator's shortcuts.

Hash tables aren't proved, but whatever they say is checked. Neither are choices
that only affect speed and memory, such as when a leap is worth making.

## What isn't proved yet

- **That checking always ends.** Soundness doesn't need that.
- **Anything in the other crates.** For `bloop-ascii verify`, that is reading the
  files, and the constants that say which Bloop functions to run. Other commands
  of `bloop-ascii` only convert between formats.
- **That normal forms are unique.** The rules say that a rewrite without an
  equation unfolds calls until there are none left, in any order. It isn't
  proved that this always ends, or that the order doesn't matter. Soundness
  doesn't need either.

## Checking it

With `verus` installed and on the path, either of these checks the proofs, and
fails without it:

```sh
cargo test -p bloop-spec
cargo test --all
```

A plain `cargo test` leaves them out. CI checks them on every push. To do it
without Cargo:

```sh
verus --no-cheating spec/main.rs
verus --crate-type=lib --crate-name=bloop --edition=2024 bloop/src/lib.rs
```

The first checks the definitions and the rules, and the second checks the crate.

The proofs are for the version of Verus in `verus-version`, and another one may
reject them. To use a newer one, change it there, the version of its macro in
`bloop/Cargo.toml`, and the version of Rust in `.github/workflows/ci.yml`.

## What has to be trusted

Verus itself, its library `vstd`, the Z3 solver, and the Rust compiler. The proofs
assume nothing: a test makes sure of that. One function isn't checked, which
makes the text of an error message, and nothing is said about it.

To compile the crate, only a macro of Verus is needed, which leaves out
the contracts and proofs. The crate isn't linked with anything of it.
