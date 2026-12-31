# Named text

Named text is how people write Bloop programs. It's raw text with names, comments, free
spacing, and parentheses around terms:

```
# Joins two strings.
define f.append v1 0.(f.append v0 v1) 1.(f.append v0 v1)

# Joining is associative.
rewrite t.if_empty (f.append (f.append e v1) v2) B
rewrite t.if_zero (f.append (f.append 0.v0 v1) v2) B
rewrite t.if_one (f.append (f.append 1.v0 v1) v2) B
induct t.flipped f.append
  (f.append v1 v2)
  (f.append (f.append v0 v1) v2)
  t.if_empty t.if_zero t.if_one
rewrite t.associative (f.append (f.append v0 v1) v2) B t.flipped

qed t.associative (f.append (f.append v0 v1) v2) (f.append v0 (f.append v1 v2))
```

```sh
cargo run --release -p bloop-named-text -- check program.bloop
```

## The rules

- **Names.** `define` is followed by the name of the new function, and `rewrite` and
  `induct` by that of the new theorem. A function's name is `f.` and one or more printable
  ASCII characters other than `(`, `)`, `#` and `@`. A theorem's starts with `t.`. No two
  functions have the same name, and no two theorems.
- **Spacing.** Spaces, tabs and line breaks separate words. How many there are, and which,
  doesn't matter. There don't have to be any next to a parenthesis.
- **Comments** go from `#` to the end of the line. Even there, only printable ASCII and
  tabs are allowed, so that nothing can hide in one.
- **Parentheses** can be around any call, and have to be around exactly one:
  `(f.append v0 v1)`. After some leading bits, they are around the call after those:
  `0.(f.append v0 v1)`. Other terms can't have any, and no call can have more than one pair.
- Everything else is as in raw text: `e`, variables like `v1`, leading bits like `0.v0`,
  and paths of `S`, `A` and `B`. The equations of a function are `f.append@e`,
  `f.append@0` and `f.append@1`.

## Laying it out

```sh
cargo run --release -p bloop-named-text -- format program.bloop
```

This puts a command on one line if it fits into 80 characters, and otherwise each of its
terms. A call that is on one line has parentheses. One that doesn't fit has none, and its
arguments are below it. Names and comments stay as they are, and so do blank lines between
commands, but only one in a row.

It makes sure that the result is for the same Bloop program, and leaves the file alone
otherwise.

## As a layer

`bloop/src/layer.rs` explains what a layer is. The functions of this one are written in
Bloop, and `build` generates them. They come after those of raw text, and use some of its
helpers, mostly for numbers.

A program of this layer has two parts:

1. The names that it gives, in order, as a list. A name is its characters without the dot,
   so `f.append` is `fappend`. Each character is a 1 and then its 7 bits, the lowest one
   first, and 8 zeros end a name. After the last name comes `01`.
2. A Bloop program, with one more bit after the start of each call: 1 if it has parentheses,
   and 0 if not. So a call starts with `111` or `110` and not with `11`.

What people have to know about its functions, to know what a text means:

| Function | What it does |
| --- | --- |
| `tokenize` | Leaves out comments. Each word is followed by one space, and each parenthesis is a word. A character that a comment can't have is kept, so that the text isn't valid. |
| `print` | Writes the second part as words like that, first with marks for names and numbers, and then with those put in. This is like raw text, but for the rules above. Where a command gives a name, it writes the next one from the list. For function number 3, it writes the name of the fourth function in the list, and the same for theorems. |
| `lower` | Skips the names, and copies the second part without the bits for parentheses. |
| `canonicalize` | Replaces the names by `f.0`, `f.1` and so on, and `t.0`, `t.1`, and makes the bits for parentheses 0. |

`build/printer.rs` has one table that says how a program is structured, and what `print`
writes for each bit. `lower` and `canonicalize` follow the same table.

Nobody has to know how the others work. `parse` finds the program for some words, and
`lift` gives default names to a Bloop program. `well_formed` only accepts a program if

- it ends properly, and stands for a Bloop program,
- its names fit its commands: there is one for each that gives a name, of the right kind and
  in the same order,
- all names are allowed, and those of functions are all different, and those of theorems,
- and there is a name for each function and theorem that is used.

It's proved that these make a layer (`proofs/src/named_text`). So a text that is accepted
says exactly one program, whatever mistakes there may be in `parse` or `well_formed`. The
proof doesn't say that every good text is accepted. For that, tests compare the functions
with a simple version of named text in Rust, in `tests/model`.

## Looking up names

`print` has to find the name for a number, and `parse` the number for a name. Both use a
small library, `build/list.rs`, which other layers can use as well:

- `LIST_ITEM` gives item number n of a list. It skips the n items before that, in powers of
  2, the largest first. To skip 8 items, it skips 4 of them twice, and so on.
- `LIST_LOOK_UP` gives the number of an item in a list. For that, it makes a table with a
  hash and a number for each item, which is remembered as well. It keeps the entries whose hash starts with the right bit, and then those with
  the right next bit, 12 times. For the few that are left, it compares the items.

These are fast because the evaluator remembers calls. So however many items are asked for,
it goes over a list about once, and each item only takes a few steps after that. They are
proved to give the same as the simple ways (`proofs/src/named_text/list.rs`): counting to
item number n, and going through all items until one is right.

It's also why the functions that go over a text only carry the list of all names. Those of
functions or theorems follow from that, and are only worked out once.

## Going over long strings

How long reading takes grows in proportion to the text. `tests/scaling.rs` makes sure of
that, for both kinds of text and many kinds of contents. To see which functions do most of
the work for a file:

```sh
cargo run --release -p bloop-named-text -- profile program.bloop
```

It's easy to lose this in Bloop, by going over a long string at each step of a function that
goes over another one. So:

- To choose between two values, use `or`. `append` works too if one of the two is empty,
  but it's meant for putting strings together.
- Look at a bit only when it's its turn. The evaluator can go over many bits at once, but
  only if what a function does with them doesn't depend on later ones.
- A function should call itself only once in each step, with a choice of what for. The
  build script makes sure of that.
- If the value of a choice is a recursive call, put it second in `or`. Then nothing has to
  wait for it.
