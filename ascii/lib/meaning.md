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

parses `claims.bloop`, applies `MEANING`, and has `bloop::check_claims` check
that `program.bin` proves the result. It has to be accepted by the checker, its
functions have to start with the same ones, and each statement has to be among
its `qed`s. It may define more functions and state more, as proofs often do.
Then the command says how many statements were proved, which is worth a look:
a file that claims nothing is proved by any program.

It doesn't matter where the program comes from. If it is wrong, it isn't
accepted, or doesn't state what was claimed.

`bloop-proofs check` does the same with the claims in
`proofs/src/canonical/statement.rs`.

## How it works

The function reads a bit at a time, like the printer, and follows the printer's
stack with `NEXT`, so it knows what each bit is part of. It leaves bits out, or
copies them, or leaves out what a `qed` cites and then copies the statement.
`build/meaning.rs` has the rules.
