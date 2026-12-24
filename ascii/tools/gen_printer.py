"""Generates printer.bloop, the second part of the Bloop printer for
canonical ASCII, after lib/decimal.bloop. The crate's build script runs it,
so printer.bloop is not stored in the repository. To see it:

    python3 tools/gen_printer.py              # printer.bloop
    python3 tools/gen_printer.py --table      # its functions and symbols, for printer.md

The printer is a state machine over the program's bits. Its state, in the
second argument, is the text to print next (as an index code, (1 b)* 0),
followed by a stack of 5-bit symbols saying what the grammar expects next.
An index being read keeps its bits, also as an index code, after its symbol.

Each input bit is handled by a dispatch tree: one function per prefix of a
symbol code, reading the code a bit at a time, whose leaves are the actions.

Functions are numbered after those of decimal.bloop, which must come first.
"""

import sys

FIRST = 17  # decimal.bloop defines f0 through f16.

# Functions defined in decimal.bloop.
TAIL, SUCC, APPEND, AND, NOT, NONEMPTY, DROP = 0, 1, 2, 3, 4, 5, 6
DECIMAL = 16


# Terms, printed in canonical ASCII.

class E:
    def atoms(self, bits=""):
        return [bits or "e"]


class Bits:
    def __init__(self, bits, rest):
        self.bits, self.rest = bits, rest

    def atoms(self, bits=""):
        return self.rest.atoms(bits + self.bits)


class V:
    def __init__(self, n):
        self.n = n

    def atoms(self, bits=""):
        return [f"{bits}.v{self.n}" if bits else f"v{self.n}"]


class C:
    def __init__(self, f, a, b):
        self.f, self.a, self.b = f, a, b

    def atoms(self, bits=""):
        head = f"{bits}.f{self.f}" if bits else f"f{self.f}"
        return [head] + self.a.atoms() + self.b.atoms()


def text(t):
    return " ".join(t.atoms())


e = E()
v0, v1 = V(0), V(1)


def lit(bits, rest=e):
    """Bits, then rest."""
    return Bits(bits, rest) if bits else rest


def concat(*parts):
    """Appends several terms."""
    parts = [p for p in parts if not isinstance(p, E)]
    if not parts:
        return e
    result = parts[-1]
    for p in reversed(parts[:-1]):
        result = C(APPEND, p, result)
    return result


def and_(c, x):
    return C(AND, c, x)


def not_(c):
    return C(NOT, c, e)


def ascii_bits(s):
    """ASCII text: each byte's bits, least significant first."""
    return "".join("".join("1" if b >> i & 1 else "0" for i in range(8)) for b in s.encode())


def code_of(bits):
    """An index code, (1 b)* 0, for some bits."""
    return "".join("1" + b for b in bits) + "0"


ERRBYTE = "00000000"  # never appears in canonical ASCII


# Definitions, numbered in order.

defs = []  # (name, base, step0, step1, description)


def next_number():
    return FIRST + len(defs)


def define(name, base, step0, step1, description):
    n = next_number()
    defs.append((name, base, step0, step1, description))
    return n


def param_fn(name, body, description):
    """A function of its second argument: callers pass e first."""
    return define(name, body, e, e, description)


LEAD = define("lead", lit("0", v1), lit("0", v1), lit("1", v1),
              "x's first bit (0 if x is empty), followed by p")
STARTS0 = define("starts0", e, lit("1"), e, "1 if x starts with 0, else e")
STARTS1 = define("starts1", e, e, lit("1"), "1 if x starts with 1, else e")
n = next_number()
EQUAL = define("equal",
               not_(v1),
               and_(C(STARTS0, v1, e), C(n, v0, C(TAIL, v1, e))),
               and_(C(STARTS1, v1, e), C(n, v0, C(TAIL, v1, e))),
               "1 if x and p are the same string, else e")
n = next_number()
TAKE = define("take", e,
              C(LEAD, v1, C(n, v0, C(TAIL, v1, e))),
              C(LEAD, v1, C(n, v0, C(TAIL, v1, e))),
              "the first |x| bits of p, padded with 0s")
n = next_number()
REVAPP = define("revapp", v1, C(n, v0, lit("0", v1)), C(n, v0, lit("1", v1)),
                "x reversed, followed by p")
n = next_number()
PAIRS = define("pairs", lit("0"), lit("10", C(n, v0, e)), lit("11", C(n, v0, e)),
               "the index code (1 b)* 0 of the bits x")
# In unpair and after, p is e when the next bit of the code is a marker (1
# for another bit, 0 for the end), and 1 when it is a bit. Each step makes
# exactly one recursive call: with strict evaluation, a recursive call in
# both branches of a conditional would double the work at every bit.
n = next_number()
UNPAIR = define("unpair", e,
                and_(v1, lit("0", C(n, v0, e))),
                C(APPEND, and_(v1, lit("1")), C(n, v0, not_(v1))),
                "the bits of an index code x, given p = e")
n = next_number()
AFTER = define("after", e,
               concat(and_(v1, C(n, v0, e)), and_(not_(v1), v0)),
               C(n, v0, not_(v1)),
               "what follows an index code x, given p = e")
ACCOK = param_fn("accok",
                 C(APPEND, C(STARTS0, v1, e), C(STARTS1, C(TAIL, v1, e), e)),
                 "nonempty if the index code p has no trailing 0")

# Symbols. 00000 is the error state, which is also what an empty stack reads as.

SYMBOLS = ["ERR", "CMD", "CMD0", "CMD1", "NL",
           "TERMF", "TERMF0", "TERMF1", "TERMR", "TERMR0", "TERMR1", "BITF", "BITR",
           "IDXM", "IDXD", "FACT", "EQN", "CASE", "CASE1",
           "PATHS", "PATHS0", "PATHS1", "PATH", "PATH0", "PATH1", "JUST"]
CODE = {s: format(i, "05b") for i, s in enumerate(SYMBOLS)}
SYMBOL_OF = {c: s for s, c in CODE.items()}

# Inside an action, v1 is the input bit followed by the stack below the symbol.
REST = C(TAIL, v1, e)


def say(s, symbols=(), extra=""):
    """An action's result: the text s to print, then a new stack: symbols
    (with extra bits after the first) on top of the rest."""
    symbols = list(symbols)
    stack = "".join(CODE[x] for x in symbols[:1]) + extra + "".join(CODE[x] for x in symbols[1:])
    return lit(code_of(ascii_bits(s)) + stack, REST)


ERROR = lit(code_of(ERRBYTE) + CODE["ERR"])
QUIET_ERR = lit(code_of("") + CODE["ERR"])


def index(s, *then):
    """Print s, then begin reading an index (an empty code after IDXM), then the given symbols."""
    return say(s, ["IDXM", *then], extra="0")


def transition(sym, b):
    """The action for a symbol and an input bit."""
    if sym == "ERR":
        return QUIET_ERR
    if sym in ("CMD", "NL"):
        return say("\n" if sym == "NL" else "", [f"CMD{b}"])
    if sym == "CMD0":
        return (say("define", ["TERMF", "TERMF", "TERMF", "NL"]) if b == 0
                else say("rewrite", ["FACT", "PATHS", "JUST", "NL"]))
    if sym == "CMD1":
        return (index("induct f", "TERMF", "TERMF", "FACT", "FACT", "FACT", "NL") if b == 0
                else say("qed", ["EQN", "TERMF", "TERMF", "NL"]))
    for prefix, sp, dot in [("TERMF", " ", ""), ("TERMR", "", ".")]:
        if sym == prefix:
            return say("", [f"{prefix}{b}"])
        if sym == prefix + "0":
            if b == 0:
                return say(" e" if prefix == "TERMF" else "")
            return say("", ["BITF" if prefix == "TERMF" else "BITR"])
        if sym == prefix + "1":
            return index(sp + dot + "v") if b == 0 else index(sp + dot + "f", "TERMF", "TERMF")
    if sym in ("BITF", "BITR"):
        return say((" " if sym == "BITF" else "") + str(b), ["TERMR"])
    if sym == "IDXM":
        if b == 1:
            return say("", ["IDXD"])
        # The index is complete, and its code is the rest of the stack. Print
        # its numeral in decimal, unless the code has a trailing 0.
        ok = C(ACCOK, e, REST)
        numeral = C(REVAPP, C(UNPAIR, REST, e), e)
        good = C(APPEND, C(PAIRS, C(DECIMAL, numeral, e), e), C(AFTER, REST, e))
        return concat(and_(ok, good), and_(not_(ok), ERROR))
    if sym == "IDXD":
        return say("", ["IDXM"], extra="1" + str(b))
    if sym == "FACT":
        return say("", ["TERMF" if b == 0 else "EQN"])
    if sym == "EQN":
        return index(" f", "CASE") if b == 0 else index(" t")
    if sym == "CASE":
        return say("@e") if b == 0 else say("", ["CASE1"])
    if sym == "CASE1":
        return say(f"@{b}")
    if sym == "PATHS":
        return say("", [f"PATHS{b}"])
    if sym == "PATHS0":
        return ERROR if b == 0 else say(" S", ["PATH"])  # an empty path has no canonical form
    if sym == "PATHS1":
        return say(" A" if b == 0 else " B", ["PATH"])
    if sym == "PATH":
        return say("", [f"PATH{b}"])
    if sym == "PATH0":
        return say("") if b == 0 else say("S", ["PATH"])
    if sym == "PATH1":
        return say("A" if b == 0 else "B", ["PATH"])
    if sym == "JUST":
        return say("", ["EQN"]) if b == 0 else say("")
    raise ValueError(sym)


def leaf(code):
    sym = SYMBOL_OF.get(code)
    if sym is None:
        return QUIET_ERR  # unused codes cannot occur, but would act as errors
    return concat(and_(C(STARTS0, v1, e), transition(sym, 0)),
                  and_(C(STARTS1, v1, e), transition(sym, 1)))


# The dispatch tree: one function per code prefix of length 4, 3, 2, 1, 0,
# defined children first.
node = {}
for length in range(4, -1, -1):
    for i in range(2 ** length):
        p = format(i, f"0{length}b") if length else ""
        if length == 4:
            s0, s1 = leaf(p + "0"), leaf(p + "1")
        else:
            s0, s1 = C(node[p + "0"], v0, v1), C(node[p + "1"], v0, v1)
        desc = f"dispatch on a symbol code starting {p}" if p else "dispatch on a symbol code"
        node[p] = define(f"dispatch {p or '(root)'}", QUIET_ERR, s0, s1, desc)
DISPATCH = node[""]

IS_NL = C(EQUAL, v1, lit(CODE["NL"]))
IS_CMD = C(EQUAL, v1, lit(CODE["CMD"]))
FINAL = param_fn("final",
                 concat(and_(IS_NL, lit(ascii_bits("\n"))),
                        and_(not_(C(APPEND, IS_NL, IS_CMD)), lit(ERRBYTE))),
                 "the text printed at the end of a program, with stack p")

FIVE = lit("11111")
STACK = C(AFTER, v1, e)


def step(b):
    return C(DISPATCH, C(TAKE, FIVE, STACK), lit(str(b), C(DROP, FIVE, STACK)))


n = next_number()
RUN = define("run",
             C(APPEND, C(UNPAIR, v1, e), C(FINAL, e, STACK)),
             C(APPEND, C(UNPAIR, v1, e), C(n, v0, step(0))),
             C(APPEND, C(UNPAIR, v1, e), C(n, v0, step(1))),
             "the text of the rest of a program x, in state p")
START = lit(code_of("") + CODE["CMD"])
PRINT = define("print",
               C(RUN, e, START),
               C(RUN, lit("0", v0), START),
               C(RUN, lit("1", v0), START),
               "the canonical ASCII text of a program x")


def main():
    if sys.argv[1:] == ["--table"]:
        for i, (name, *_, desc) in enumerate(defs):
            print(f"f{FIRST + i}\t{name}\t{desc}")
        print()
        for s in SYMBOLS:
            print(f"{CODE[s]}\t{s}")
    else:
        for _, b, s0, s1, _ in defs:
            print(f"define {text(b)} {text(s0)} {text(s1)}")


if __name__ == "__main__":
    main()
