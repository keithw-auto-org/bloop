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
- **Parentheses** can be around any term, and have to be around exactly one. There can be
  only one pair at the same place. After some leading bits, they are around the rest of
  the term: `0.(f.append v0 v1)`.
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

A program of this layer is like a Bloop program, with two differences. There are extra
items in between: a name after the start of each command that has one, and parentheses
around terms. And where a Bloop program has the number of a function or theorem, this has
its name. For each bit of the Bloop program, there's a 0 and then the bit. The others are:

| Item | Bits |
| --- | --- |
| the start of a name | `1010`, then 1 if this gives it to something new, then 1 if it's a theorem's |
| a character of a name, without its `f.` or `t.` | `100`, then its 8 bits |
| the end of a name | `1011` |
| `(` | `110` |
| `)` | `111` |

What people have to know about its functions, to know what a text means:

| Function | What it does |
| --- | --- |
| `tokenize` | Leaves out comments. Each word is followed by one space, and each parenthesis is a word. A character that a comment can't have is kept, so that the text isn't valid. |
| `print` | Writes a program as words like that. This is like raw text, but for the rules above. It writes names as they are in the program. |
| `lower` | Leaves out parentheses, and names where they are given. Where one is used, it puts the number of the function or theorem that it was given to. |
| `canonicalize` | Leaves out parentheses, and replaces each name by that number, everywhere. So the first function's name is `f.0`. |

Nobody has to know how the others work. `parse` finds the program for some words, and
`lift` gives default names to a Bloop program. `well_formed` only accepts a program if
`print` can write it, if every name that is used was given to something, and if those are
allowed and all different.

It isn't proved yet that these make a layer. Tests compare them with a simple version of
named text in Rust, in `tests/model`.

## Looking up names

`lower` has to find the number for each name. For that, it makes a dictionary: a list of
the names that the program gives, each with a short hash and its number. `LOOK_UP` works
out the hash of a name, and goes over the dictionary a few times. Each time, `FILTER` only
keeps the entries that also have the next 2 bits of the hash. A few entries are left then,
and `FIND` compares their names.

That would be slow, but the evaluator remembers calls. All names whose hashes start the
same way have their first steps in common, so in effect it makes a search tree while it
goes. A hash is better for this than the name itself, because many names start alike.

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
