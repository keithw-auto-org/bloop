# `printer.bloop`: the printer that defines canonical ASCII

Canonical ASCII is defined by this printer. A text is the canonical form of
a program exactly when `f60`, applied to the program's bits, normalizes to
that text:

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
result, after `decimal.bloop`.

## What it prints

For a well-formed program, `f60` prints exactly what the reference printer
in `src/lib.rs` prints: each command's atoms separated by single spaces,
then a line feed. For bits that are not a well-formed program, it prints a
0x00 byte, which never appears in canonical ASCII, so no malformed program
can be certified as any text. That covers a program cut off partway through
a command, an empty rewrite path, and an index with a trailing 0.

The printer prints itself: certifying `decimal.bloop` followed by
`printer.bloop` succeeds, so the printer's own text is the canonical form
of its own program.

## How it works

The printer reads the program one bit at a time. Its state, the second
argument of `f59`, has two parts:

- **The text to print next,** as an index code, `(1 b)* 0`. `f59` prints it
  with `f24` and passes the rest on, so each step can choose both its text
  and its next state in one result.
- **A stack of 5-bit symbols,** saying what the grammar expects next, top
  first. While an index is being read, its bits so far follow its symbol,
  also as an index code, most recent bit first.

On each input bit, `f59` takes the top symbol (`f21`) and the stack below it
(`f6`), and dispatches on the symbol's code through a tree of functions,
`f57` at the root down to `f27`–`f42`, one bit of the code per function.
Each leaf is an action for one symbol: given the input bit followed by the
rest of the stack, it returns the text to print and the new stack.

When the program ends, `f58` prints a final line feed if the stack is just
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
numeral is printed in decimal with `f16`, after checking with `f26` that it
has no trailing 0.

## The functions

| Function | Computes |
| --- | --- |
| `f17 x p` | lead: x's first bit (0 if x is empty), followed by p |
| `f18 x e` | 1 if x starts with 0, else e |
| `f19 x e` | 1 if x starts with 1, else e |
| `f20 x p` | 1 if x and p are the same string, else e |
| `f21 x p` | the first \|x\| bits of p, padded with 0s |
| `f22 x p` | x reversed, followed by p |
| `f23 x e` | the index code of the bits x |
| `f24 x e` | the bits of an index code x |
| `f25 x e` | what follows an index code x |
| `f26 e p` | nonempty if the index code p has no trailing 0 |
| `f27`–`f42` | dispatch on the last bit of a symbol code: the actions |
| `f43`–`f57` | dispatch on the earlier bits; `f57` is the root |
| `f58 e p` | the text printed at the end of a program, with stack p |
| `f59 x p` | the text of the rest of a program x, in state p |
| `f60 x e` | the canonical ASCII text of a program x |

Functions written `f e p` take their argument second: their first argument
is always `e`, so their definitions have one real body, the base case.

`f24` and `f25` read an index code with their second argument recording
whether the next bit is a marker or a bit. Each makes exactly one recursive
call per bit: since normalization evaluates both branches of a conditional,
a recursive call in each branch would double the work at every bit.
