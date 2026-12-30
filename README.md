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
equation that the program states is true. To know what that means, read
[`spec/language.rs`](spec/language.rs), about 250 lines. [`spec/README.md`](spec/README.md)
says what is proved, what isn't, and what has to be trusted.

People read programs as text. A language for that is a *layer* on Bloop, made of a few
functions written in Bloop. If it's proved that they fit together, the checker can also
promise something about a text: that it's written like exactly one program, and that
everything this states is true. The first layer is raw text, as in the example: the
plainest way to write a Bloop program. [`spec/README.md`](spec/README.md) explains
layers, and [`raw-text/lib/layer.md`](raw-text/lib/layer.md) this one.

People rather write *named text*, which has names, comments and parentheses. Its
functions work, but it isn't proved yet that they make a layer.
[`named-text/lib/layer.md`](named-text/lib/layer.md) has its rules and an example. There's
also a formatter for it.

## Using it

```sh
# Verify what a text states, if it has its own proof.
cargo run --release -p bloop-proofs -- verify program.bloop

# Convert between text and the binary format.
cargo run --release -p bloop-raw-text -- to-binary program.bloop program.bin
cargo run --release -p bloop-raw-text -- to-text program.bin program.bloop

# See what a text states, without its proof. Then verify that with another program,
# whoever made it.
cargo run --release -p bloop-raw-text -- claims program.bloop claims.bloop
cargo run --release -p bloop-proofs -- verify claims.bloop program.bin

# Check a program in the binary format. This needs nothing but the checker.
cargo run --release -p bloop -- program.bin
```

## What is here

| Directory | What it has |
| --- | --- |
| `bloop` | The checker. It's linked with nothing but Rust's standard library |
| `spec` | What Bloop is, formally, and a proof that its rules are sound |
| `raw-text` | Raw text, the first layer: programs as text. Its functions are written in Bloop |
| `named-text` | Named text: how people write programs, with names, comments and parentheses. It isn't proved to be a layer yet |
| `prove` | A library for making proofs |
| `proofs` | The proof in Bloop that raw text is a layer |

`cargo test` runs the tests. `cargo test --all` also checks the proofs about the
checker, and needs Verus.
