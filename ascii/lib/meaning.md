# What a program claims

`MEANING` is a Bloop function that says what a program in canonical ASCII
means: what it defines and what it claims, without its proof. `f656 x e` is a
Bloop program again, with the same commands as the program x, except that

| Command | Becomes |
| --- | --- |
| `define` | the same |
| `qed` | the same statement, citing `t0` |
| `rewrite` | nothing |
| `induct` | nothing |

Which theorem has a statement is part of the proof, so every `qed` cites `t0`
instead. The definitions have to stay, because a statement refers to its
functions by number.

This is all that a person has to read of a program. To see it:

```sh
cargo run --release -p bloop-ascii -- claims program.bloop
```

## Checking that a program proves some claims

```sh
cargo run --release -p bloop-ascii -- verify claims.bloop program.bin
```

parses `claims.bloop`, applies `MEANING`, and checks
that `program.bin` proves the result. It has to be accepted by the checker, its
functions have to start with the same ones, and each statement has to be among
its `qed`s. It may define more functions and state more, as proofs often do.
Then the command says how many statements were proved, which is worth a look:
a file that claims nothing is proved by any program.

It doesn't matter where the program comes from. If it is wrong, it isn't
accepted, or doesn't state what was claimed.

`bloop-proofs check` does the same with the claims in
`proofs/src/canonical/statement.rs`.

## What is proved about it

A mistake here could go unnoticed, for instance if some `qed`s were left out.
So there is a second description, which only looks at a program's text and is
easy to read. A line that starts with `d` stays. A line that starts with `q`
becomes `qed t0` and what it has from its second space on. Any other line is left
out. `proofs/src/meaning/filter.rs` makes that a Bloop function, without using
anything of `MEANING`.

It is proved, for every program, that both say the same, and that what a
well-formed program claims is a well-formed program. It is also proved that what a
program claims is followed by what the commands after it claim, so a source can be
read one line at a time.

`bloop-proofs verify` checks these proofs and those about the printer and parser,
and then some claims. That is the complete check: see `spec/README.md`.

```sh
cargo run --release -p bloop-proofs -- export meaning meaning.bin
cargo run --release -p bloop-proofs -- check meaning meaning.bin
```

## How it works

The function reads a bit at a time, like the printer, and follows the printer's
stack with `NEXT`, so it knows what each bit is part of. It leaves bits out, or
copies them, or leaves out what a `qed` cites and then copies the statement.
`build/meaning.rs` has the rules.
