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

## What isn't proved yet

- **That the rest of the checker follows the rules.** Only decoding is proved.
- **That normal forms are unique.** The rules say that a rewrite without an
  equation unfolds calls until there are none left, in any order. It isn't
  proved that this always ends, or that the order doesn't matter. Soundness
  doesn't need either.

## Checking it

```sh
verus spec/main.rs
verus --crate-type=lib --crate-name=bloop --edition=2024 bloop/src/lib.rs
```

The first checks the definitions and the rules, and the second checks the crate.
This was done with Verus 0.2026.12.20.7c69201. The proofs have no `assume` or
`admit`. One function has `external_body`, which makes the text of an error
message, and nothing is assumed about it. Verus itself, its library `vstd`, and
the Z3 solver have to be trusted, and so does the Rust compiler.
