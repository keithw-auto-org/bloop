# The parser of canonical ASCII

`PARSE` is a Bloop function that reads canonical ASCII. For the canonical
text of a program it gives a 1 and then the program's bits, and for anything
else it gives nothing. That is proved, for every bitstring (see "What the
certificate proves" in `printer.md`):

1. It accepts every text that the printer prints without NUL, and gives the
   program that was printed.
2. Whatever it accepts, the printer prints as that text again.

`bloop_ascii::parse` runs it, one line at a time. Its definitions come after the
printer's, and `build/parser.rs` generates them. They aren't meant to be read as
Bloop: the two theorems say all that matters about them.

The parser is careless: it guesses what a text says, prints that, and compares. So
it may take something for a number that isn't one, or that is far too large. It
only ever works out the lowest 32 bits of a number, as many as an index can have,
and those only depend on its last 32 digits. So such a guess takes little time. If
there was more to the number, the comparison fails.

## How it works

`READ` turns a text into a program, a bit at a time. It is a state machine
with two tables, like the printer: what to output, and the next state. It
looks only at the bits that it needs to tell what comes next. After the first
letter of `define`, say, it skips the rest. So it is right about text that the
printer prints, but careless about anything else.

`PARSE` makes up for that. It accepts a text if

- the text has no NUL (`NUL_FREE`), and
- printing what `READ` gives is exactly the text.

This is what makes the second theorem hold. The first one takes most of the
proof, since it says that `READ` undoes the printer.

A parser that rejected wrong text itself, without printing, could satisfy the
same two theorems, and then take this one's place.

## The functions

| Function | Name | Computes |
| --- | --- | --- |
| `f130 t e` | `NUL_FREE` | 1 if the text t has no NUL, else e |
| `f131 x e` | `CODE` | x with a 1 before each bit: its index code without the 0 at the end |
| `f132 x e` | `TWICE` | twice the numeral x |
| `f133 x p` | `PLUS` | the numeral p plus the length of x |
| `f134 x e` | `TEN` | ten times the numeral x |
| `f135 x p` | `CUT` | the numeral for the first bits of x, as many as p has |
| `f136 x p` | `VALUE` | the numeral for a list of decimal digits, cut like that |
| `f553 t s` | `READ_FROM` | the bits for the text t, from the state s |
| `f554 t e` | `READ` | the bits for the text t, if it is canonical |
| `f555 t e` | `PARSE` | 1 and then the program for the text t, or e |

The functions in between are the tables of `READ_FROM`.
