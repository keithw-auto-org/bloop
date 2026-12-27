# Bloop

Bloop is a small logic for facts about functions on strings of bits. A program
defines functions, proves equations about them, and states the ones that matter.
The checker says whether every proof is right.

```
define v1 0.f0 v0 v1 1.f0 v0 v1
rewrite f0 f0 e v1 v2 B
rewrite f0 f0 0.v0 v1 v2 B
rewrite f0 f0 1.v0 v1 v2 B
induct f0 f0 v1 v2 f0 f0 v0 v1 v2 t0 t1 t2
rewrite f0 f0 v0 v1 v2 B t3
qed t4 f0 f0 v0 v1 v2 f0 v0 f0 v1 v2
```

Here `f0` joins two strings, and the last line states that it doesn't matter which
two of three are joined first.

## Why to believe it

The checker is written in Rust, and proved right with
[Verus](https://github.com/verus-lang/verus): if it accepts a program, every
equation that the program states is true. And if it accepts a program for some
claims in a text file, the claims that you see in the file are true. To know what
that means, read
[`spec/language.rs`](spec/language.rs), about 250 lines. [`spec/README.md`](spec/README.md)
says what is proved, what isn't, and what has to be trusted.

## Using it

```sh
# Check a program in the binary format.
cargo run --release -p bloop -- program.bin

# Convert between that and text.
cargo run --release -p bloop-ascii -- to-binary program.bloop program.bin
cargo run --release -p bloop-ascii -- to-ascii program.bin program.bloop

# See what a program claims, without its proof.
cargo run --release -p bloop-ascii -- claims program.bloop

# Check that a program proves some claims, whoever made it.
cargo run --release -p bloop-ascii -- verify claims.bloop program.bin

# The same, after also checking the proofs that text is read right.
cargo run --release -p bloop-proofs -- verify claims.bloop program.bin
```

## What is here

| Directory | What it has |
| --- | --- |
| `bloop` | The checker. It's linked with nothing but Rust's standard library |
| `spec` | What Bloop is, formally, and a proof that its rules are sound |
| `ascii` | Canonical ASCII: a printer and parser for programs as text, written in Bloop |
| `prove` | A library for making proofs |
| `proofs` | Proofs in Bloop, about canonical ASCII |

`cargo test` runs the tests. `cargo test --all` also checks the proofs about the
checker, and needs Verus.
