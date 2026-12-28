# The parser of canonical ASCII

`ASCII_PARSE` is a Bloop function that reads canonical ASCII. For the canonical text of
a program, it gives the program's bits. That is proved, for every program: see
`layer.md`.

For anything else, it gives something that doesn't matter. The parser is only a guess,
and whoever runs it has to print that and compare. So nobody has to read or trust it.
Its definitions come after the printer's, and `build/parser.rs` generates them.

## How it works

It turns a text into a program, a bit at a time. It is a state machine
with two tables, like the printer: what to output, and the next state. It
looks only at the bits that it needs to tell what comes next. After the first
letter of `define`, say, it skips the rest. So it is right about text that the
printer prints, but careless about anything else.

So it may take something for a number that isn't one, or that is far too large. It
only ever works out the lowest 32 bits of a number, as many as an index can have,
and those only depend on its last 32 digits. So such a guess takes little time.

## The functions

These are the parser's functions, and then the layer's others.

| Function | Name | Computes |
| --- | --- | --- |
| `f131 t e` | `NUL_FREE` | 1 if the text t has no NUL, else e |
| `f132 x e` | `CODE` | x with a 1 before each bit: its index code without the 0 at the end |
| `f133 x e` | `TWICE` | twice the numeral x |
| `f134 x p` | `PLUS` | the numeral p plus the length of x |
| `f135 x e` | `TEN` | ten times the numeral x |
| `f136 x p` | `CUT` | the numeral for the first bits of x, as many as p has |
| `f137 x p` | `VALUE` | the numeral for a list of decimal digits, cut like that |
| `f554 t s` | `READ_FROM` | the bits for the text t, from the state s |
| `f555 t e` | `ASCII_PARSE` | the program for the text t, if it is canonical |
| `f563 x q` | `WELL_FORMED_FROM` | 1 if x is what the stack q of nonterminals stands for, else e |
| `f564 x e` | `ASCII_WELL_FORMED` | 1 if x is a Bloop program, else e |

The functions in between are the tables of `READ_FROM` and `WELL_FORMED_FROM`. The
second needs few of its own, since it shares most with the printer.

Only the proof uses `NUL_FREE`: it's proved that a program is well-formed exactly if the
printer prints no NUL for it.
