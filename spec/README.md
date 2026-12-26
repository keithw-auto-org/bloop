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

The decoder in the `bloop` crate, `bloop/src/decode.rs`, is proved to be exact:

- `unpad` gives the bits that a file's bytes hold, as `holds` in `language.rs`
  says, and fails if they hold none.
- `decode` gives the program whose encoding some bits are, and fails if there
  is none, or only one with an empty path, which the rules never accept.
- `split_first` gives the bits of one command and those after it, and fails if
  the bits don't start with one.

This is about the code that runs. The contracts and proofs are part of its
source, and nothing of them is left when it is compiled. `bloop/src/proof.rs` says
what each Rust value stands for in terms of `language.rs`.

Most of the store of terms, `bloop/src/store.rs`, is proved too. Each id stands
for one term, as `at` says, and keeps standing for it as the store grows. Adding
a term, writing one out, looking at its root, moving leading bits, following a
path, and filling the hole that leaves all do what they should. `bloop/src/words.rs`
has the arithmetic of bits packed in words.

The store finds terms with a hash table that isn't proved. It checks whatever
the table says, so a mistake there could only make it store a term twice.

## What isn't proved yet

- **That the checker follows the rules.** In the store, matching, substitution and
  collection are left, and then the evaluator and the commands.
- **That normal forms are unique.** The rules say that a rewrite without an
  equation unfolds calls until there are none left, in any order. It isn't
  proved that this always ends, or that the order doesn't matter. Soundness
  doesn't need either.

## Checking it

CI checks the proofs on every push, and fails if Verus rejects any. So does an
ordinary `cargo test`, if Verus is installed. If it isn't, the test shows as
ignored. To run only this, and insist on it:

```sh
REQUIRE_VERUS=1 cargo test -p bloop-spec
```

or, without Cargo:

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
