# Canonical ASCII as a layer

A layer is a language on top of Bloop. Seven functions in Bloop say what a text in it
means, and a few equations about them have to be proved. `bloop/src/layer.rs` explains
that in general. Canonical ASCII is the first layer, and as simple as one can be:

- **Its programs are Bloop programs,** in the binary format. So `lower` does nothing.
- **A text is exactly as the printer prints it.** No spacing or comments are ignored,
  so `tokenize` does nothing.
- **Everything matters for the meaning.** Every program is its own canonical form, so
  `canonicalize` and `lift` do nothing.

That leaves three functions:

| In the layer | Name | What it is |
| --- | --- | --- |
| `print` | `ASCII_PRINT` | what defines canonical ASCII: see `printer.md` |
| `parse` | `ASCII_PARSE` | its guess at the program of a text: see `parser.md` |
| `well_formed` | `WELL_FORMED` | which bitstrings are Bloop programs: see `bloop/src/grammar.rs` |
| the other four | `SAME` | its argument, unchanged |

## What is proved

The proof is a Bloop program like any other, which the `proofs` crate makes. It starts
with the definitions of these functions, and states six equations with `qed`:

```
and (well_formed x) (parse (print x)) = and (well_formed x) x
and (well_formed x) (tokenize (print x)) = and (well_formed x) (print x)
and (well_formed x) (canonicalize x) = and (well_formed x) (lift (lower x))
and (well_formed x) (lower (canonicalize x)) = and (well_formed x) (lower x)
and (well_formed x) (and (well_formed (canonicalize x)) 1) = and (well_formed x) 1
and (well_formed x) (and (below (lower x)) 1) = and (well_formed x) 1
```

`and c x` is x if c isn't empty, and otherwise nothing. So these say something about
programs that are well-formed, and nothing about anything else. The first says that
parsing undoes printing, so no text is that of two programs. The second says that what is
printed is itself a text of the program. The next two say that what is ignored is exactly
what `canonicalize` makes the same, and the fifth that a canonical form is a program too.
The last says that a program is lowered to a Bloop program. For canonical ASCII, that is
word for word what the fifth says. All but the first are easy here.

A layer's definitions start with those of the layer below. Here, that is Bloop itself:
see `bloop/src/grammar.rs`. Canonical ASCII only uses three of those functions: `and`,
`same`, and `WELL_FORMED`, which is `below` in the last equation.

## Verifying a text

```sh
cargo run --release -p bloop-proofs -- verify text.bloop
cargo run --release -p bloop-proofs -- verify text.bloop program.bin
```

The first is for a text with its own proof. The second is for one that may have none,
like the claims that `bloop-ascii claims` gives: then the program has to prove all that
the text states. Proof steps in the text don't matter for that.

If this accepts them, the text is what the printer prints for exactly one program, and
everything that this states with a `qed` is true. To know what that is, read the text's
`define`s and `qed`s. What they mean is in `spec/language.rs`, and how they are written
is defined by the printer.

`bloop-ascii verify` does the same without checking the proof about the layer. Then the
text is still what the printer prints for the program that was checked. It's only not
certain that there is no other.
