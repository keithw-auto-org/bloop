# Printing a numeral in decimal

The first part of the Bloop printer that defines canonical ASCII prints
numbers. `printer.md` explains the rest. `build/decimal_library.rs` generates
its functions, `f2` through `f17`. Before them come the two that every layer starts with,
`f0` and `f1`.

`f17 n e` is the decimal text of the numeral `n`. For example,
`rewrite f17 1011 e B` adds the fact `f17 1011 e = 10001100 11001100`, the
text `13`. (A literal is written without spaces; the space here separates
the two bytes.)

## Conventions

- **Numerals** are binary, least significant bit first, with no trailing
  zeros, so 13 is `1011` and zero is `e`. Trailing zeros are tolerated, and
  print the same.
- **Text** is a string of bytes, each written least significant bit first.
  The character `0` (0x30) is `00001100`, and the digit d is that byte plus
  d.
- **Digit lists** hold a decimal number as its digits, least significant
  first, each written in unary as d ones followed by a `0`. So 205 is
  `11111 0 0 11 0` (spaces added for reading), and zero is the empty list.
- **Unary counts** in `f8` through `f11` are strings of ones, at most 19.

Functions are numbered in order of definition. One-argument functions
ignore their second argument, which callers write as `e`.

## The functions

| Function | Computes |
| --- | --- |
| `f0 x p` | and: p if x is nonempty, else `e` |
| `f1 x e` | same: x |
| `f2 x e` | tail: x without its first bit |
| `f3 n e` | successor of a numeral |
| `f4 x p` | append: x followed by p |
| `f5 x e` | not: `1` if x is empty, else `e` |
| `f6 x e` | nonempty: `1` if x is nonempty, else `e` |
| `f7 x p` | drop: p without its first \|x\| bits |
| `f8 t e` | `1` if the count t is at least 10, else `e` |
| `f9 t e` | the ones digit of t: t − 10 if t is at least 10, else t |
| `f10 t e` | the carry of t, as a bit: `1` if t is at least 10, else `0` |
| `f11 p e` | the count in the state p, plus p's carry (see `f13`) |
| `f12 p e` | at the end of a digit list: the digit `1` if p's carry is 1, else nothing |
| `f13 D p` | double: 2D plus a carry, for a digit list D |
| `f14 n e` | the digit list of a numeral |
| `f15 t e` | the ASCII byte for the unary digit t |
| `f16 D p` | the text of a digit list, most significant digit first |
| `f17 n e` | the decimal text of a numeral |

## How it works

**`f8`, `f9`, `f10`** are written with the abbreviation recipe from the
design doc, one body per case of t, all three computing the same thing.
`f8` tests whether dropping 9 ones leaves anything; `f9` and `f10` use the
conditional pattern `f4 f0 c x f0 f5 c e y` ("if c then x else y") on `f8`.

**`f13` doubles a digit list** with a carry in. Its second argument is a
state: the carry bit, followed by twice the ones read so far in the
current digit. Each `1` of the digit adds `11` to the state. At the digit's
terminating `0`, `f11` adds the carry to the doubled count, giving a total
from 0 to 19; the output is that total's ones digit (`f9`), then a `0`, and
the new state is its carry (`f10`). At the end of the list, `f12` emits a
final digit `1` if a carry is left over. Callers start the state as `0` or
`1`, the carry in.

**`f14` reads a numeral from its least significant bit.** The digits of
2w + b are the digits of w, doubled, with carry b. Because the recursion
reaches the end of the numeral before doubling, this is Horner's rule from
the most significant bit.

**`f15` makes a digit's byte** by applying successor to `00001100` once
per one in the digit.

**`f16` prints a digit list** most significant digit first. Its second
argument counts the ones of the current digit. At the digit's terminating
`0`, it prints the rest of the list first, then this digit's byte, which
reverses the order.

**`f17` prints a numeral:** the text of its digit list, or `0` if the list
is empty, using the same conditional pattern.
