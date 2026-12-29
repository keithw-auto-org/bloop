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

`check_claims` in `bloop/src/claims.rs` compares two programs. The first may have no
proof, like a list of claims, and proof steps in it don't matter:

> If it accepts them, the second program follows the rules, and everything that the
> first one states is true of the functions that it defines.

So to believe a claim, it's enough to read the claims and `language.rs`. Nothing
about the program that proves them has to be read, or the rules.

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
| `runner.rs` | The value of a Bloop function is the one that `language.rs` defines |
| `layer.rs` | What a text in some language on top of Bloop says |
| `grammar.rs` | Which functions in Bloop say what a Bloop program is |
| `agreement.rs` | They accept exactly what the decoder does |

`unfolding.rs` has facts about the rules that justify the evaluator's shortcuts.

Hash tables aren't proved, but whatever they say is checked. Neither are choices
that only affect speed and memory, such as when a leap is worth making.

## Languages on top of Bloop

People don't want to read bits, or `f55`. So there can be languages on top of Bloop,
called layers. A layer is made of seven functions, written in Bloop. There are two steps
from a text to a Bloop program, and each has a function that defines it, one that says
what it ignores, and one that goes back:

| | Text to program | Program to Bloop |
| --- | --- | --- |
| What defines the step | `print` | `lower` |
| What it ignores | `tokenize` | `canonicalize` |
| The way back | `parse` | `lift` |

The seventh is `well_formed`, which says whether something is a program of the layer. As
for any condition, nothing means no, and anything else means yes. Six equations have to be proved. They are only for programs P that are
well-formed, and say nothing about anything else:

1. `parse (print P) = P`
2. `tokenize (print P) = print P`
3. `canonicalize P = lift (lower P)`
4. `lower (canonicalize P) = lower P`
5. `well_formed (canonicalize P)`, which as an equation is
   `and (well_formed (canonicalize P)) 1 = 1`
6. `below (lower P)`, where `below` says what a Bloop program is

None is about texts in general. That a text has only one reading, and that `parse` finds
it, follows from the first. So it's also proved that a text that is refused as such isn't
that of any program.

`ProvedLayer` in `bloop/src/layer.rs` takes such functions, with a proof of these in
Bloop. It checks that proof with the checker that is proved here, and what the equations
mean is worked out in Verus. So nothing in between is taken on trust. Then it reads
texts, with one check for each: that the text and what is printed for the program have
the same tokens. It promises this:

> If it accepts a text, that is written like exactly one program of the layer, but for
> what `tokenize` ignores. That stands for a Bloop program, and everything that this
> states is true. The programs that stand for the same are exactly those with the same
> canonical form, which is one of them. What is printed for
> the program is a text of it as well.

`says_one_thing` says the core of this about texts and programs alone, without any code
that reads them: a text is that of some program of the layer exactly if there is one
Bloop program that it says, and only that one.

The proof of what is stated can be in the text itself (`check`), or a separate program
(`verify`). In either case:

- **`parse` and `lift` don't have to be read or trusted.** If they were wrong, the
  equations wouldn't hold, or the check would fail.
- **Nothing that is shown is without effect** on the Bloop program, but for what
  `canonicalize` makes the same, like names. And that really has none. This is about
  the program, not only about what it states: a proof step is part of it, but doesn't
  change which equations are stated.
- **Nothing can say that `print` and `lower` are right.** They define the language: a
  program has no other meaning than the one that lowering it gives. So people have to
  read them, and `tokenize` and `canonicalize`. They also have to read `well_formed`, if
  it decides which of two readings is meant.

For now, `lower` has to give a Bloop program. It could also give a program of another
layer, to be lowered again.

A layer's definitions start with those of the layer below. What it may use of that is
only its `well_formed`, which is `below` in the last equation, and two functions that are
the same for all layers: `and`, which the equations use to say "for all well-formed
programs", and `same`, which gives its argument, for where a layer has nothing to do. For
now, the layer below is always Bloop itself, in `bloop/src/grammar.rs`. Its `well_formed`
is a grammar of the binary format, written in Bloop. It's proved in `agreement.rs` that
this accepts exactly what the decoder in Rust does. So a text that has a reading is never
refused for what it's lowered to.

Canonical ASCII is the first layer. It ignores nothing: a text is exactly what is
printed, and a program is what it's lowered to. So four of its functions are `same`. `ascii/lib/layer.md` explains it.

## What isn't proved yet

- **That checking always ends.** Soundness doesn't need that.
- **That good input is accepted.** Tests cover that.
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

- **What the promises say.** That is `language.rs`, and for a text also what defines
  its layer. For canonical ASCII, that is the printer. The rules in `rules.rs`
  don't have to be trusted, since they are proved sound.
- **Verus, its library `vstd`, and the Z3 solver.** That includes what `vstd` says of
  Rust's own vectors, slices and sorted map.
- **The Rust compiler, and Verus's macro,** which leaves out the contracts and proofs
  when the crate is compiled. Nothing else of Verus is needed for that, and the
  crate isn't linked with anything of it.
- **The code around it:** what reads the files, and what says which functions make up
  the layer. `ProvedLayer::new` rejects wrong ones for which the equations don't hold,
  but the printer is the one that it's told.

About 25 functions in the crate aren't checked by Verus, and are marked
`external_body`. Most belong to hash tables, and whatever those say is checked. The
others decide when to collect terms, forget a theorem, or make a leap, make the text of
errors, or stop the program. None has a contract, so nothing is proved with them, but
they do have to be safe Rust: the crate forbids unsafe code.

Tests in `tests/verus.rs` make sure of all this: that there is no `assume` or
`admit`, which functions aren't checked, that those promise nothing, and that Cargo
and Verus see the same code. They look at the source as text, so they catch mistakes
rather than ill will.
