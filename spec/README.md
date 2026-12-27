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

`Certified::verify` in `bloop/src/certified.rs` does this for claims written as
text, and says something about the text itself:

> If it accepts a program for a source, the source is the printed text of some
> program. The claims, when printed, are what a simple rule makes of the source, and
> no other program is printed like that. And every claim is true.

So whatever program a person takes the visible claims to be, all that it states is
true. `verify_bytes` says the same about the bytes of two files.

For canonical ASCII, the rule is in `proofs/src/meaning/filter.rs`: a line that
starts with `d` stays, a line that starts with `q` becomes `qed t0` and what it has
from its second space on, and any other line goes. So those are the claims that a
person sees. This promise doesn't mention how text is parsed, or in what parts.

That rests on six equations about the printer, the parser, and the rule, which are
proved in Bloop. `Certified::new` checks those proofs, with the checker that is
proved here, for exactly these equations. What they mean is worked out in Verus.
Nothing is taken on trust in between. To use it:

```sh
cargo run --release -p bloop-proofs -- verify claims.bloop program.bin
```

Most of the time, about two seconds, goes to making the proofs. With exported ones,
it only checks them:

```sh
cargo run --release -p bloop-proofs -- export canonical canonical.bin
cargo run --release -p bloop-proofs -- export meaning meaning.bin
cargo run --release -p bloop-proofs -- verify claims.bloop program.bin canonical.bin meaning.bin
```

`bloop-ascii verify` runs the same code to find the claims and check the program,
but doesn't check those proofs again. Its promise, `verify_source` in `layer.rs`, is
that every claim is true, and that the claims are what `PARSE` and `MEANING` give, if
the two equations about reading a source in parts are.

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
| `certified.rs` | What the proofs about a layer mean for the text of a source |

`unfolding.rs` has facts about the rules that justify the evaluator's shortcuts.

Hash tables aren't proved, but whatever they say is checked. Neither are choices
that only affect speed and memory, such as when a leap is worth making.

## What isn't proved yet

- **That checking always ends.** Soundness doesn't need that.
- **That good input is accepted.** Tests cover that. To run a function on a source
  may take a limited number of steps, more than twice what canonical ASCII needs.
  If that isn't enough, the error says so. It's a rule of thumb, not a bound on
  memory, and there is no limit when a program is checked.
- **Anything in the other crates.** That is reading files, printing the answer, and
  making proofs, which are checked whoever makes them.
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

- **What the promises say.** That is `language.rs`, and for claims written as text
  also the printer and the rule, which are Bloop functions. The rules in `rules.rs`
  don't have to be trusted, since they are proved sound.
- **Verus, its library `vstd`, and the Z3 solver.** That includes what `vstd` says of
  Rust's own vectors, slices and sorted map.
- **The Rust compiler, and Verus's macro,** which leaves out the contracts and proofs
  when the crate is compiled. Nothing else of Verus is needed for that, and the
  crate isn't linked with anything of it.
- **The code around it:** what reads the files, and what says which numbers the
  layer's functions have. `Certified::new` rejects wrong numbers, but the rule and the
  printer are the ones that it's told.

About 25 functions in the crate aren't checked by Verus, and are marked
`external_body`. Most belong to hash tables, and whatever those say is checked. The
others decide when to collect terms or make a leap, make the text of errors, or stop
the program. None has a contract, so nothing is proved with them, but they do have
to be safe Rust: the crate forbids unsafe code.

Tests in `tests/verus.rs` make sure of all this: that there is no `assume` or
`admit`, which functions aren't checked, that those promise nothing, and that Cargo
and Verus see the same code. They look at the source as text, so they catch mistakes
rather than ill will.
