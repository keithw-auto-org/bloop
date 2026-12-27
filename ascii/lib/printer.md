# The printer that defines canonical ASCII

Canonical ASCII is defined by this printer. A text is the canonical form of
a program exactly when it contains no NUL and `f128`, applied to the
program's bits, normalizes to that text:

```
rewrite f128 PROGRAM e B
qed t0 f128 PROGRAM e TEXT
```

where `PROGRAM` is the program's bits as a literal and `TEXT` is the text's
bytes, each least significant bit first. After the printer's definitions,
those two commands are a proof that a program has a text, which any Bloop
checker can check. `check_printed` in `src/lib.rs` makes and checks one.

The parser, described in `parser.md`, goes from a text to its program. It is
proved to undo the printer, so it needs no such proof for each text.

The printer's first part, `f0` through `f16`, prints numbers. `decimal.md`
explains it. This file explains the rest.

The printer is not stored in the repository. The crate's build script
generates it, from the same rules as the table below, and has it print
itself. `bloop_ascii::PRINTER` is that text, and `PACKED_PRINTER` the same
program in the binary format.

## What it prints

The input to `f128` is a sequence of complete binary commands, without
the storage padding. Each index is canonical and every rewrite path is
nonempty. The output has one space between atoms and one line feed after
each command, including the last. The empty program prints nothing.

This is a syntactic condition. For example, `rewrite e S` has a spelling
even though the checker requires the first step to select a side.
An index has at most 32 bits, so the largest number is 4294967295.

On other inputs the result contains a NUL byte. For instance, both
one-bit inputs `0` and `1` print exactly one NUL. Thus any injectivity
claim must restrict the domain, for example to inputs whose output is
NUL-free.

## What is proved about it

Write P for the printer and N for the aligned NUL-free test. The parser gives
a 1 and then a program for some texts, and nothing for the others.

The proof is a Bloop program like any other. It starts with the definitions of the
printer and the parser, and states these six theorems about them with `qed`:

1. **The parser is complete.** If N(P(x)), then it gives x for P(x).
2. **The parser is sound.** If it gives x for a text t, any text at all,
   then P(x) = t.
3. If N(P(x)), then P(x) = P(y) exactly when x = y.
4. The binary grammar accepts x exactly when N(P(x)).
5. If N(P(x)), then P(x followed by y) = P(x) followed by P(y).
6. If the parser accepts s and t, it accepts s followed by t, and gives both
   programs, one after the other.

So the parser accepts exactly the canonical texts, and reads them right.
`parser.md` explains how it works.

The fourth result concerns syntax before storage padding. The grammar in
`proofs/src/text/grammar.rs` shares stack symbols and bitstring
operations with the printer. It specifies its own productions, including
the index and path restrictions, without emitting or inspecting text.
The proof inducts on the input from an arbitrary stack, then specializes
to the initial stack. Its index case uses the digit proof for arbitrary
lengths.

The last two results are what let `bloop-ascii` run the printer and the parser on
one command at a time.

`proofs/src/text/statement.rs` says what the proof has to have: the
exact printer, parser and grammar, and these six statements.

Run the following from the repository root.

```sh
cargo test --release --workspace
cargo run --release -p bloop-proofs -- export text text.bin
cargo run --release -p bloop-proofs -- check text text.bin
cargo run --release -p bloop-proofs -- export text text.bloop
cargo run --release -p bloop-proofs -- check text text.bloop
```

Both commands use ASCII for filenames ending in `.bloop` and packed
bytes otherwise. The ordinary `bloop` command also checks the file, as it does any
program, but only `bloop-proofs check` makes sure that it states these theorems.

`bloop-ascii` converts programs between the two forms, with the printer and
the parser. It doesn't check the proofs in them; `bloop` does that.

```sh
cargo run --release -p bloop-ascii -- to-ascii program.bin program.bloop
cargo run --release -p bloop-ascii -- to-binary program.bloop program.bin
```

The printer prints itself, so its own text is the canonical form of its own
program.

## How it works

The printer reads the program one bit at a time. It keeps a stack of
symbols, which say what the grammar expects next, top first. At the start
there is only `CMD`. For each input bit, the symbol on top is taken off, and
the rules below say what to print and what to put in its place. `SAY` and
`NEXT` are those two halves of the rules, and `RUN` follows them.

When the program ends, `FINAL` prints a line feed if the stack is just `NL`
(a command has just finished), nothing if it is just `CMD` (the program is
empty), and 0x00 otherwise.

## The rules

What is printed is in backticks. Then come the symbols that go on the
stack, top first. "Nothing" just takes the symbol off.

| Symbol | On a 0 | On a 1 |
| --- | --- | --- |
| CMD | CMD0 | CMD1 |
| CMD0 | `define` TERMF TERMF TERMF NL | `rewrite` FACT PATHS JUST NL |
| CMD1 | `induct f` IDXM TERMF TERMF FACT FACT FACT NL | `qed` EQN TERMF TERMF NL |
| NL | line feed CMD0 | line feed CMD1 |
| TERMF | TERMF0 | TERMF1 |
| TERMF0 | ` e` | BITF |
| TERMF1 | ` v` IDXM | ` f` IDXM TERMF TERMF |
| TERMR | TERMR0 | TERMR1 |
| TERMR0 | nothing | BITR |
| TERMR1 | `.v` IDXM | `.f` IDXM TERMF TERMF |
| BITF | ` 0` TERMR | ` 1` TERMR |
| BITR | `0` TERMR | `1` TERMR |
| FACT | TERMF | EQN |
| EQN | ` f` IDXM CASE | ` t` IDXM |
| CASE | `@e` | CASE1 |
| CASE1 | `@0` | `@1` |
| PATHS | PATHS0 | PATHS1 |
| PATHS0 | ERR | ` S` PATH |
| PATHS1 | ` A` PATH | ` B` PATH |
| PATH | PATH0 | PATH1 |
| PATH0 | nothing | `S` PATH |
| PATH1 | `A` PATH | `B` PATH |
| JUST | EQN | nothing |

Three more symbols aren't in the table:

- **`IDXM` and `IDXD`** read an index. The bits so far are on the stack below
  them, as an index code, the most recent first. On a 1, `IDXM` becomes
  `IDXD`, which adds the next bit and becomes `IDXM` again. On a 0, the index
  is complete: it is printed in decimal, and taken off. It is an error instead
  if its last bit was a 0, or if it has more than 32 bits.
- **`ERR`** is for a program that is malformed. It replaces the whole stack
  and stays there, so that `FINAL` prints 0x00.

## The symbols

| Code | Symbol | Expects |
| --- | --- | --- |
| `00000` | ERR | nothing: the program is malformed, and the rest is ignored |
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

The stack is a string of these 5-bit symbols' codes.

## The functions

The names are the ones in `bloop_ascii::functions`, which has the functions
of its first part too.

| Function | Name | Computes |
| --- | --- | --- |
| `f17 x e` | `STARTS0` | 1 if x starts with 0, else e |
| `f18 x e` | `STARTS1` | 1 if x starts with 1, else e |
| `f19 x p` | `EQUAL` | 1 if x and p are the same string, else e |
| `f20 x p` | `REVAPP` | x reversed, followed by p |
| `f21 x e` | `UNPAIR` | the bits of an index code x |
| `f22 x e` | `AFTER` | what follows an index code x |
| `f23 x e` | `ACCOK` | nonempty if the index code x has at most 32 bits, and no trailing 0 |
| `f24`–`f70` | `SAY`, the last | what to print, for an input bit and then the stack |
| `f71`–`f125` | `NEXT`, the last | the new stack, for the same |
| `f126 e p` | `FINAL` | the text printed at the end of a program, with stack p |
| `f127 x p` | `RUN` | the text of the rest of a program x, with stack p |
| `f128 x e` | `PRINT` | the canonical ASCII text of a program x |

`SAY` and `NEXT` look at six bits, the input bit and the top symbol, one per
function. Each has its own functions for that, except where the same one
does for several prefixes. The last function looks at the first bit.

Functions written `f e p` take their argument second: their first argument
is always `e`, so their definitions have one real body, the base case.

`UNPAIR` and `AFTER` read an index code with their second argument recording
whether the next bit is a marker or a bit. Each makes exactly one recursive
call per bit. This keeps the work linear in the length of the code even
with an evaluator that evaluates both branches of a conditional.
