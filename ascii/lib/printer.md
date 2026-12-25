# `printer.bloop`: the printer that defines canonical ASCII

Canonical ASCII is defined by this printer. A text is the canonical form of
a program exactly when it contains no NUL and `f60`, applied to the
program's bits, normalizes to that text:

```
rewrite f60 PROGRAM e B
qed t0 f60 PROGRAM e TEXT
```

where `PROGRAM` is the program's bits as a literal and `TEXT` is the text's
bytes, each least significant bit first. No Bloop parser is needed. Any
parser can propose a program for a text, and that pair of commands, after
the printer's definitions, is a certificate that the Bloop checker checks.
`certify` in `src/lib.rs` does exactly this.

`printer.bloop` comes after `decimal.bloop` (see `decimal.md`), whose
functions `f0` through `f16` it uses, so its own are numbered from `f17`.
It is canonical ASCII, so it has no comments; this file explains it.

`printer.bloop` is not stored in the repository. The crate's build script
generates it with `build/printer.rs`, which writes its longer terms from
a table of the state machine's actions; `bloop_ascii::PRINTER` holds the
result, after `decimal.bloop`. The build also combines the generated
definitions with the decimal library in `bloop_ascii::PACKED_PRINTER`.
The certificate checker reads this packed program directly. A test
compares its bytes with the encoding of the complete ASCII version.

## What it prints

The input to `f60` is a sequence of complete binary commands, without
the storage padding. Each index is canonical and every rewrite path is
nonempty. The output has one space between atoms and one line feed after
each command, including the last. The empty program prints nothing.

This is a syntactic condition. For example, `rewrite e S` has a spelling
even though the checker requires the first step to select a side.
Indices in Bloop are unbounded. The Rust parser covers the subset whose
indices fit in `u32`.

On other inputs the result contains a NUL byte. For instance, both
one-bit inputs `0` and `1` print exactly one NUL. Thus any injectivity
claim must restrict the domain, for example to inputs whose output is
NUL-free. The low-level `check_printed` checks exact output even for
errors. The higher-level `certify` first parses canonical text, which
excludes NUL.

## What the certificate proves

Write P for the printer and N for the aligned NUL-free test. R is a
Bloop reader. Its behavior on other text is unconstrained. The Bloop
recognizer C checks N(t) and compares P(R(t)) with the entire input t.
This comparison catches misspellings even in bits that R skips.

The certificate contains six `qed` commands, in order.

1. If N(P(x)), then R(P(x)) = x.
2. If N(P(x)), then P(x) = P(y) exactly when x = y.
3. C(P(x)) = N(P(x)).
4. If C(t), then P(R(t)) = t.
5. The binary grammar accepts x exactly when N(P(x)).
6. If N(P(x)), then P(x followed by y) = P(x) followed by P(y).

The fifth result concerns syntax before storage padding. The grammar in
`proofs/src/canonical/grammar.rs` shares stack symbols and bitstring
operations with the printer. It specifies its own productions, including
the index and path restrictions, without emitting or inspecting text.
The proof inducts on the input from an arbitrary stack, then specializes
to the initial stack. Its index case uses the digit proof for arbitrary
lengths.

The sixth result is what lets `certify` and `bloop-ascii` run the printer
on one command at a time. Printing a whole program at once takes memory
for every bit of it.

The checker in `proofs/src/canonical/statement.rs` requires the exact
printer, NUL test and grammar prefix, the recognizer definition for the
same reader, and all six statements. The generator in `proofs/src/canonical`
uses printer-specific rules for the first, fifth and sixth results. The second
uses the first as a lemma with only general string rules and the fact
that N is boolean.

Run the following from the repository root.

```sh
cargo test --release --workspace
cargo run --release -p bloop-proofs -- export canonical.bin
cargo run --release -p bloop-proofs -- check canonical.bin
cargo run --release -p bloop-proofs -- export canonical.bloop
cargo run --release -p bloop-proofs -- check canonical.bloop
```

Both commands use ASCII for filenames ending in `.bloop` and packed
bytes otherwise. The Bloop printer writes the ASCII, which takes a while
for a program this size. To check it, the Rust parser reads it first; use
the packed file to avoid that step.
The ordinary `bloop` command checks any packed derivation, including
older certificates with fewer statements. Regenerate those files for
the six-statement `bloop-proofs check` policy.

`bloop-ascii` converts programs between the two forms, using the printer in
both directions. It doesn't check the proofs in them; `bloop` does that.

```sh
cargo run --release -p bloop-ascii -- to-ascii program.bin program.bloop
cargo run --release -p bloop-ascii -- to-binary program.bloop program.bin
```

The printer prints itself: certifying `decimal.bloop` followed by
`printer.bloop` succeeds, so the printer's own text is the canonical form
of its own program.

## How it works

The printer reads the program one bit at a time. Its state, the second
argument of `RUN`, has two parts:

- **The text to print next,** as an index code, `(1 b)* 0`. `RUN` prints
  it with `UNPAIR` and passes the rest on, so each step can choose both its
  text and its next state in one result.
- **A stack of 5-bit symbols,** saying what the grammar expects next, top
  first. While an index is being read, its bits so far follow its symbol,
  also as an index code, most recent bit first.

On each input bit, `RUN` takes the top symbol (`TAKE`) and the stack below
it (`DROP`), and dispatches on the symbol's code through a tree of
functions, one bit of the code per function, with `DISPATCH` at the root.
Each leaf is an action for one symbol: given the input bit followed by the
rest of the stack, it returns the text to print and the new stack.

When the program ends, `FINAL` prints a final line feed if the stack is just
`NL` (a command has just finished), nothing if it is just `CMD` (the
program is empty), and 0x00 otherwise.

## The symbols

| Code | Symbol | Expects |
| --- | --- | --- |
| `00000` | ERR | nothing: an error has been printed, and the rest is ignored |
| `00001` | CMD | the first bit of a command's code |
| `00010`, `00011` | CMD0, CMD1 | the second bit of a command's code |
| `00100` | NL | the next command, after printing a line feed |
| `00101` | TERMF | a term, starting a new atom (printed after a space) |
| `00110`, `00111` | TERMF0, TERMF1 | the second bit of a term's code |
| `01000` | TERMR | the rest of a term after leading bits |
| `01001`, `01010` | TERMR0, TERMR1 | the second bit of its code |
| `01011`, `01100` | BITF, BITR | a bit of a term: the first of its atom, or a later one |
| `01101` | IDXM | an index's next marker: 1 for another bit, 0 for the end |
| `01110` | IDXD | an index's next bit |
| `01111` | FACT | a fact: a term or an equation |
| `10000` | EQN | an equation: a function's or a theorem's |
| `10001`, `10010` | CASE, CASE1 | an equation's case: `e`, `0`, or `1` |
| `10011`–`10101` | PATHS, PATHS0, PATHS1 | a path's first letter |
| `10110`–`11000` | PATH, PATH0, PATH1 | a path's next letter, or its end |
| `11001` | JUST | a rewrite's equation, or none |

An empty stack reads as `00000`, so it behaves as an error. A command
pushes the symbols for its arguments, then `NL`. When an index ends, its
numeral is printed in decimal with `DECIMAL`, after checking with `ACCOK`
that it has no trailing 0.

## The functions

The names are the ones in `bloop_ascii::functions`, which has the functions
of `decimal.bloop` too.

| Function | Name | Computes |
| --- | --- | --- |
| `f17 x p` | `LEAD` | x's first bit (0 if x is empty), followed by p |
| `f18 x e` | `STARTS0` | 1 if x starts with 0, else e |
| `f19 x e` | `STARTS1` | 1 if x starts with 1, else e |
| `f20 x p` | `EQUAL` | 1 if x and p are the same string, else e |
| `f21 x p` | `TAKE` | the first \|x\| bits of p, padded with 0s |
| `f22 x p` | `REVAPP` | x reversed, followed by p |
| `f23 x e` | `PAIRS` | the index code of the bits x |
| `f24 x e` | `UNPAIR` | the bits of an index code x |
| `f25 x e` | `AFTER` | what follows an index code x |
| `f26 e p` | `ACCOK` | nonempty if the index code p has no trailing 0 |
| `f27`–`f42` | | dispatch on the last bit of a symbol code: the actions |
| `f43`–`f57` | `DISPATCH`, the last | dispatch on the earlier bits, from the root |
| `f58 e p` | `FINAL` | the text printed at the end of a program, with stack p |
| `f59 x p` | `RUN` | the text of the rest of a program x, in state p |
| `f60 x e` | `PRINT` | the canonical ASCII text of a program x |

Functions written `f e p` take their argument second: their first argument
is always `e`, so their definitions have one real body, the base case.

`UNPAIR` and `AFTER` read an index code with their second argument recording
whether the next bit is a marker or a bit. Each makes exactly one recursive
call per bit. This keeps the work linear in the length of the code even
with an evaluator that evaluates both branches of a conditional.
