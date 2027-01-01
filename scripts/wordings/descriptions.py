"""Objects that a sentence describes: `Let $m$ be the smallest positive integer with $m^2>10$.`

The condition behind the noun belongs to the description. Taken for an assumption, it leaves `m` the smallest positive integer, and the
claims about `m` still look right. So the test looks at the value of the definition as well as at the claims. It does not compare a
sentence with another wording, which could have the same error: what the words mean stands here in Python (`NOUNS`, `CONDITIONS`, …). The
definition, the conditions on the letters that it depends on, and the claims are evaluated for the numbers of `D` and the sets of `SETS`,
and have to agree with it for each of them.

The letter of the condition is one of the description (`the smallest positive integer $k$ with $k^2>10$`), the one that is being defined,
or there is none (`the smallest positive integer whose square is greater than $10$`). A condition about a letter from before is an
assumption where the description names that letter as well (`the smallest divisor of $n$ with $n>4$`).

Behind a form (`the smallest integer of the form $2t$ with $t\\in[0,3]$`), the condition is about the letters of the form, and says what they
are. Without it they are integers.

Some sentences have no clear meaning and must not be read (`unclear`): a condition that names nothing of the description, a condition on
the objects that are counted that names their number, `and` next to `or`, a claim with the letter of the description, which is unknown
behind it, and a bound on the letter of a form that does not say what kind of number the letter is (`of the form $2t$ with $t>1$`)."""

import collections
import functools
import itertools
import re
import zlib

from .formulas import Bad, Parser

WHOLE = range(-12, 13)
D = [*WHOLE, -0.5, 0.5, 4.5, 7.5]  # (most of the conditions hold for some number that is not whole: a lost `integer` shows)
# the values of a letter in front of a claim, and of one that a definition depends on
FRONT = [*range(-5, 11), 12, 4.5]


class Numbers(frozenset):
    """A set of numbers, finite or not (then the model has a few of its elements)."""

    finite = True


SETS = [Numbers(s) for s in ((), (1, 4, 5, 8), (-3, 2, 4, 7, 12), (0.5, 3, 4, 10), (4, 6), (2, 3, 5), (2, 4, 5, 9))]
SETS[-1].finite = False
RANGES = {"\\mathbb{R}": D, "\\mathbb{Z}": WHOLE, "\\mathbb{N}": range(13), "\\mathbb{R} \\to \\mathrm{Prop}": SETS}


# ---- readings
TOKEN = re.compile(
    r"\\text\{ with \}|\\mathbb\{[A-Z]\}|\\mathrm\{Prop\}|\\operatorname\{\w+\}|\\[A-Za-z]+|\\[#{},]|\.\\ |,\\ |\d+|[A-Za-z]"
    r"|[<=()+,{}^_\[\]:-]|\s+"
)


def plain(s):
    """A reading in which the names of objects are letters: `K` for `k_0`, and `m` for `m_n`, the name for the one `n` in force (`m_{x}` is
    the member for `x` of a family)."""
    return re.sub(r"([a-z])_0", lambda m: m[1].upper(), s).replace("m_n", "m")


class Reader(Parser):
    """The parser of the claims, and of definitions. `m(x)`, `m_{x}` and `S(x,1)` are `("app", letter, arguments…)`."""

    def __init__(self, s):
        self.t, self.i, at = [], 0, 0
        while at < len(s):
            m = TOKEN.match(s, at)
            if not m:
                raise Bad("token at " + s[at : at + 20])
            self.t += [m.group()] if m.group().strip() else []
            at = m.end()

    def factor(self):
        if self.peek() == "\\#":
            return ("count", *self.counted())
        if self.peek(1) not in ("(", "_") or not self.peek().isalpha():
            return super().factor()
        letter, index = self.take(), self.take() == "_"
        args = [self.take("{") and self.sum() if index else self.sum()]
        while self.peek() == ",":
            args.append(self.take() and self.sum())
        self.take("}" if index else ")")
        t = ("app", letter, *args)
        if self.peek() == "^":
            self.take()
            self.take("{")
            t = ("pow", t, self.sum())
            self.take("}")
        return t

    def atom(self):
        if self.peek() != "\\operatorname{Finite}":
            return super().atom()
        self.take()
        self.take("(")
        letter = self.take()
        self.take(")")
        return ("finite", letter)

    def counted(self):
        """`\\#\\{z : P\\}`: the letter and the condition"""
        self.take("\\#")
        self.take("\\{")
        v = self.take()
        self.take(":")
        f = self.formula()
        self.take("\\}")
        return v, f

    def value(self):
        """The value of a definition: (its parameters with their ranges and conditions, the kind, the conditions on the object, each with
        its letter)."""
        if self.peek() == "\\iota":
            self.take()
            v = self.take()
            for x in ("\\in", "\\mathbb{R}", ".\\ "):
                self.take(x)
            f = self.formula()
            return (), *(extreme(v, f) or ("unique", ((v, f),)))
        if self.peek() == "\\#":
            return (), "count", (self.counted(),)
        self.take("(")
        v = self.take()
        self.take("\\in")
        T, c = self.take(), None
        while self.peek() == "\\to":
            T += " " + self.take() + " " + self.take()
        if self.peek() == "\\,":
            self.take()
            self.take("[")
            c = self.formula()
            self.take("]")
        self.take("\\mapsto")
        at = self.i
        try:
            parameters, kind, conditions = self.value()
            found = ((v, T, c), *parameters), kind, conditions
        except Bad:
            self.i = at
            if c or T != "\\mathbb{R}":
                raise
            found = (), "set", ((v, self.formula()),)
        self.take(")")
        return found


def parts(f):
    return parts(f[1]) + parts(f[2]) if f[0] == "and" else [f]


def extreme(v, f):
    """`P(v) ∧ ∀u (P(u) ⇒ v ≤ u)` describes the least number with `P`, `u ≤ v` the greatest one, and `u = v` the only one: the kind, and the
    two conditions, each with its letter"""
    *own, last = parts(f)
    if last[0] == "\\forall" and last[4][0] == "imp":
        last = (*last[:3], ("and", last[3], last[4][1]) if last[3] else last[4][1], last[4][2])
    if own and last[0] == "\\forall" and last[4][0] == "rel" and last[4][1] != "<" and set(last[4][2:]) == {("var", v), ("var", last[1])}:
        kind = "unique" if last[4][1] == "=" else "least" if last[4][2] == ("var", v) else "greatest"
        return kind, ((v, functools.reduce(lambda a, b: ("and", a, b), own)), (last[1], ranged(last)))
    return None


def ranged(q):
    """The condition of a quantifier on its letter, with the range"""
    is_ = ("num", q[2], ("var", q[1])) if q[2] in ("\\mathbb{Z}", "\\mathbb{N}") else ("true",)
    return ("and", is_, q[3]) if q[3] else is_


KNOWN, LETTERS, TRUTH = {}, {}, {}


def shared(t):
    """One object for the same part of all readings, so that each part is evaluated once."""
    if not isinstance(t, tuple):
        return t
    t = tuple(map(shared, t))
    return KNOWN.setdefault(t, t)


def letters(t):
    """The letters that a part names and does not bind."""
    if id(t) not in LETTERS:
        inside = set().union(*(letters(x) for x in t[1:] if isinstance(x, tuple)))
        if t[0] in ("var", "app", "finite"):
            inside.add(t[1])
        if t[0] in ("\\forall", "\\exists", "count"):
            inside.discard(t[1])
        LETTERS[id(t)] = tuple(sorted(inside))
    return LETTERS[id(t)]


def look(letter, e):
    if letter not in e:
        raise Bad("the letter " + letter)
    return e[letter]


def number(t, e):
    if t[0] == "lit":
        return t[1]
    if t[0] == "var":
        x = look(t[1], e)
        return x() if callable(x) else x
    if t[0] == "app":
        f = look(t[1], e)
        if not callable(f):
            raise Bad(t[1] + " with an argument")
        return f(*(number(x, e) for x in t[2:]))
    if t[0] == "op":
        x, y = number(t[2], e), number(t[3], e)
        return x + y if t[1] == "+" else x - y if t[1] == "-" else x * y
    if t[0] == "pow":
        return number(t[1], e) ** number(t[2], e)
    raise Bad("the term " + t[0])


def truth(f, e):
    """Whether a formula holds for the values `e` of its letters."""
    k = f[0]
    if k in ("\\forall", "\\exists"):
        key = (id(f), *(look(x, e) for x in letters(f)))
        if key not in TRUTH:
            _, v, T, h, b = f
            if T not in RANGES:
                raise Bad("the range " + T)
            every = [{**e, v: u} for u in RANGES[T]]
            found = (truth(b, d) for d in every if not h or truth(h, d))
            TRUTH[key] = all(found) if k == "\\forall" else any(found)
        return TRUTH[key]
    if k == "true":
        return True
    if k == "not":
        return not truth(f[1], e)
    if k == "and":
        return truth(f[1], e) and truth(f[2], e)
    if k == "or":
        return truth(f[1], e) or truth(f[2], e)
    if k == "imp":
        return not truth(f[1], e) or truth(f[2], e)
    if k == "iff":
        return truth(f[1], e) == truth(f[2], e)
    if k == "finite":
        return look(f[1], e).finite
    if k == "holds" and f[1][0] == "app":  # (`S(x,1)`: 1 is in the set S(x))
        s, *at = look(f[1][1], e), *(number(x, e) for x in f[1][2:])
        return at[-1] in (s(*at[:-1]) if callable(s) else s)
    if k == "num":
        x = number(f[2], e)
        return f[1] == "\\mathbb{R}" or whole(x) and (f[1] == "\\mathbb{Z}" or x >= 0)
    if k == "rel":
        x, y = number(f[2], e), number(f[3], e)
        return x < y if f[1] == "<" else x <= y if f[1] == "\\le" else x == y
    raise Bad(k)


# ---- what the words mean
def whole(x):
    return x == int(x)


def divides(x, y):
    return whole(x) and whole(y) and any(y == x * t for t in WHOLE)


def prime(x):
    return x in (2, 3, 5, 7, 11)


# (the noun, what stands behind its letter, the plural, the letter of the text that it names, its meaning for `x`; `e` has the values of
# the letters)
NOUNS = [
    ("positive integer", "", "positive integers", "", lambda x, e: whole(x) and x > 0),
    ("integer", "", "integers", "", lambda x, e: whole(x)),
    ("nonnegative integer", "", "nonnegative integers", "", lambda x, e: whole(x) and x >= 0),
    ("even integer", "", "even integers", "", lambda x, e: divides(2, x)),
    ("odd positive integer", "", "odd positive integers", "", lambda x, e: whole(x) and x > 0 and not divides(2, x)),
    ("prime", "", "primes", "", lambda x, e: prime(x)),
    ("prime number", "", "prime numbers", "", lambda x, e: prime(x)),
    ("real number", "", "real numbers", "", lambda x, e: True),
    ("positive real number", "", "positive real numbers", "", lambda x, e: x > 0),
    ("multiple", " of $3$", "multiples", "", lambda x, e: divides(3, x)),
    ("divisor", " of $n$", "divisors", "n", lambda x, e: divides(x, e["n"])),
    ("positive divisor", " of $n$", "positive divisors", "n", lambda x, e: x > 0 and divides(x, e["n"])),
    ("element", " of $A$", "elements", "A", lambda x, e: x in e["A"]),
    ("element", " of $[1,9]$", "elements", "", lambda x, e: 1 <= x <= 9),
]
NOUN = {noun[0]: noun for noun in NOUNS}
# (nouns that a formula with the letter `K` names)
FORMULAS = [
    ("$K\\in A$", "A", lambda x, e: x in e["A"]),
    ("$K\\in[1,9]$", "", lambda x, e: 1 <= x <= 9),
    ("$K\\in\\mathbb{N}$", "", lambda x, e: whole(x) and x >= 0),
    ("integer $K>2$", "", lambda x, e: whole(x) and x > 2),
    ("integer $K\\ge n$", "n", lambda x, e: whole(x) and x >= e["n"]),
    ("prime $K<n$", "n", lambda x, e: prime(x) and x < e["n"]),
]
# (the condition on `K`, how it is linked, the letter of the text that it names, its meaning)
CONDITIONS = [
    ("$K^2>10$", "formula", "", lambda x, e: x * x > 10),
    ("$K>n$", "formula", "n", lambda x, e: x > e["n"]),
    ("$n<K^2$", "formula", "n", lambda x, e: e["n"] < x * x),
    ("$3\\le K<8$", "formula", "", lambda x, e: 3 <= x < 8),
    ("$2^{K}<50$", "formula", "", lambda x, e: 2**x < 50),
    ("$(K-1)^2=4$", "formula", "", lambda x, e: (x - 1) ** 2 == 4),
    ("$K>3$ and $K^2\\ne25$", "formulas", "", lambda x, e: x > 3 and x * x != 25),
    ("$K<n$ and $K^2>3$", "formulas", "n", lambda x, e: x < e["n"] and x * x > 3),
    ("$K>3$ or $K^2=4$", "formulas", "", lambda x, e: x > 3 or x * x == 4),
    ("$K$ is even", "words", "", lambda x, e: divides(2, x)),
    ("$K$ is prime", "words", "", lambda x, e: prime(x)),
    ("$K$ divides $12$", "words", "", lambda x, e: divides(x, 12)),
    ("$3$ divides $K$", "words", "", lambda x, e: divides(3, x)),
    ("$K$ is not divisible by $3$", "words", "", lambda x, e: not divides(3, x)),
    ("$K$ is greater than $n$", "words", "n", lambda x, e: x > e["n"]),
    ("$K$ is even and $K>3$", "words", "", lambda x, e: divides(2, x) and x > 3),
    ("$K>3$ and $K$ divides $n$", "words", "n", lambda x, e: x > 3 and divides(x, e["n"])),
    ("$K=i^2$ for some integer $i$ and $K>n$", "words", "n", lambda x, e: x > e["n"] and any(x == i * i for i in WHOLE)),
    ("$K$ is even or $K>5$", "words", "", lambda x, e: divides(2, x) or x > 5),
    ("every integer $j>K$ satisfies $j^2>50$", "words", "", lambda x, e: all(j * j > 50 for j in WHOLE if j > x)),
    ("$j^2>50$ for every integer $j>K$", "words", "", lambda x, e: all(j * j > 50 for j in WHOLE if j > x)),
    ("there is a prime $p$ with $5<p<K$", "words", "", lambda x, e: any(prime(p) and 5 < p < x for p in WHOLE)),
    ("no prime $p$ satisfies $K<p<n$", "words", "n", lambda x, e: not any(prime(p) and x < p < e["n"] for p in WHOLE)),
]
LINKS = {
    "formula": [" such that {}", " with {}", " satisfying {}", " for which {}", " that satisfies {}", " so that {}", " such that \\[ {} \\]"],
    "formulas": [" such that {}", " with {}", " satisfying {}", " for which {}", " that satisfies {}"],
    "words": [" such that {}", " for which {}"],
}
# (conditions that name no letter)
NAMELESS = [
    (" greater than $3$", "", lambda x, e: x > 3),
    (" that is greater than $3$", "", lambda x, e: x > 3),
    (" less than $n$", "n", lambda x, e: x < e["n"]),
    (" that divides $12$", "", lambda x, e: divides(x, 12)),
    (" that is not divisible by $3$", "", lambda x, e: not divides(3, x)),
    (" dividing $n$", "n", lambda x, e: divides(x, e["n"])),
    (" whose square is greater than $10$", "", lambda x, e: x * x > 10),
    (" whose square is less than $n$", "n", lambda x, e: x * x < e["n"]),
]
# (a form with what the words behind it say of its letters, the letter of the text that they name, the numbers of this form)
FORMS = [
    ("$3k+1$", "", lambda e: {3 * k + 1 for k in WHOLE}),
    ("$3k+1$ with $k\\in\\mathbb{Z}$", "", lambda e: {3 * k + 1 for k in WHOLE}),
    ("$k^2$ with $k>2$", "", lambda e: {k * k for k in WHOLE if k > 2}),
    ("$3k+1$, where $k\\ge1$", "", lambda e: {3 * k + 1 for k in WHOLE if k >= 1}),
    ("$2k$ with $k$ odd", "", lambda e: {2 * k for k in WHOLE if not divides(2, k)}),
    ("$k^2$ for some integer $k>1$", "", lambda e: {k * k for k in WHOLE if k > 1}),
    ("$2k$ with $k>n$", "n", lambda e: {2 * k for k in WHOLE if k > e["n"]}),
    ("$2^k$ with $k\\ge1$", "", lambda e: {2**k for k in WHOLE if k >= 1}),
    ("$ij$ with integers $i>1$ and $j>2$", "", lambda e: {i * j for i in WHOLE for j in WHOLE if i > 1 and j > 2}),
    # (a letter that is no integer)
    ("$2t$ with $t\\in[0,3]$", "", lambda e: {2 * t for t in D if 0 <= t <= 3}),
    ("$2t$, where $t$ is a real number with $-1<t\\le3$", "", lambda e: {2 * t for t in D if -1 < t <= 3}),
    ("$t+1$ with $t\\in A$", "A", lambda e: {t + 1 for t in e["A"]}),
    ("$st$ with $s,t\\in[0,2]$", "", lambda e: {s * t for s in D for t in D if 0 <= s <= 2 and 0 <= t <= 2}),
]
# (the words do not say what kind of number the letter is, or how far they reach)
VAGUE = ["$2t$ with $t>1$", "$2t$, where $t>1$", "$2^k$ with $k\\ge-3$", "$k^2$ with $k>2$ or $k<-3$", "$st$ with $s>1$ and $t>2$"]
NUMBERS = [
    ("the smallest", "least"),
    ("the least", "least"),
    ("the minimal", "least"),
    ("the largest", "greatest"),
    ("the greatest", "greatest"),
    ("the maximal", "greatest"),
    ("the unique", "unique"),
    ("the only", "unique"),
]
# (the names of the objects; `k_0` is `K` in the comparison)
SYMBOLS = ["m", "k_0", "r", "N"]
MANY = [("the number of", "count"), ("the number of all", "count"), ("the set of", "set"), ("the set of all", "set")]

# `{m}`: the object, `{D}`: its description, `{C}`: a claim
OPENINGS = [
    "Let ${m}$ be {D}. Then {C}.",
    "Let ${m}$ denote {D}. Then {C}.",
    "Define ${m}$ to be {D}. Then {C}.",
    "Define ${m}$ as {D}. Then {C}.",
    "Denote by ${m}$ {D}. Then {C}.",
    "We denote by ${m}$ {D}. Then {C}.",
    "We write ${m}$ for {D}. Then {C}.",
    "Suppose that ${m}$ is {D}. Then {C}.",
    "Assume that ${m}$ is {D}. Then {C}.",
    "If ${m}$ is {D}, then {C}.",
    "Then {C} if ${m}$ is {D}.",
    "Let $b$ be an integer, and let ${m}$ be {D}. Then {C}.",
    "Let $b$ be an integer and let ${m}$ be {D}. Then {C}.",
    "Let ${m}$ be {D}, and let $b={m}+1$. Then {C}.",
    "Let ${m}$ be {D} and let $b$ be an integer with $b>7$. Then {C}.",
    "Then {C}, where ${m}$ is {D}.",
    "Then {C}, where ${m}$ denotes {D}.",
]
FAMILY = [
    "For an integer $n\\ge1$, let ${m}$ be {D}. Then {C}.",
    "For every integer $n\\ge1$, let ${m}$ be {D}. Then {C}.",
    "For each integer $n\\ge1$, let ${m}$ denote {D}. Then {C}.",
    "For $n\\ge1$, let ${m}$ be {D}. Then {C}.",
    "Given an integer $n\\ge1$, let ${m}$ be {D}. Then {C}.",
    "For an integer $n\\ge1$, define ${m}$ to be {D}. Then {C}.",
    "For an integer $n\\ge1$, define ${m}$ as {D}. Then {C}.",
    "For an integer $n\\ge1$, denote by ${m}$ {D}. Then {C}.",
    "For an integer $n\\ge1$, we write ${m}$ for {D}. Then {C}.",
]
# what the text says of the letters in front of the description
BEFORE = {
    "": [("", lambda x: True)],
    "n": [
        ("Let $n>3$ be an integer. ", lambda x: whole(x) and x > 3),
        ("Let $n$ be an integer. ", whole),
        ("Suppose that $n$ is a positive integer. ", lambda x: whole(x) and x > 0),
        ("Let $n$ be an integer with $n<8$. ", lambda x: whole(x) and x < 8),
        ("Let $n$ be an integer of the form $3k+1$ with $k\\ge1$. ", lambda x: x in {3 * k + 1 for k in WHOLE if k >= 1}),
        ("Let $n$ be an integer of the form $2t$ with $t\\in[0,3]$. ", lambda x: x in {2 * t for t in D if 0 <= t <= 3}),
    ],
    "A": [
        ("Let $A$ be a finite set of integers. ", lambda x: x.finite and all(map(whole, x))),
        ("Let $A$ be a set of real numbers. ", lambda x: True),
        ("Let $A$ be a finite set of real numbers with $4\\in A$. ", lambda x: x.finite and 4 in x),
    ],
}
# (the claim behind `Then`, a sentence behind it, the letters that it names, the meaning of both for the number `m`; some of the numbers and
# sets have it and some do not, so that a change of it shows)
CLAIMS = {
    "": [
        ("${m}>7$", "", "", [lambda m, e: m > 7]),
        ("${m}=4$", " Moreover, ${m}^2\\ne9$.", "", [lambda m, e: m == 4, lambda m, e: m * m != 9]),
        ("${m}\\le8$", " If ${m}>5$, then ${m}^2>40$.", "", [lambda m, e: m <= 8, lambda m, e: m <= 5 or m * m > 40]),
        ("${m}$ is even", "", "", [lambda m, e: divides(2, m)]),
        ("$j^2>30$ for every integer $j>{m}$", "", "j", [lambda m, e: not (whole(e["j"]) and e["j"] > m) or e["j"] ** 2 > 30]),
    ],
    "n": [
        ("${m}>n$", "", "n", [lambda m, e: m > e["n"]]),
        ("${m}\\le n$", " Moreover, ${m}^2\\ne n+1$.", "n", [lambda m, e: m <= e["n"], lambda m, e: m * m != e["n"] + 1]),
        ("${m}\\ge1$", "", "", [lambda m, e: m >= 1]),
        ("${m}$ divides $n$", "", "n", [lambda m, e: divides(m, e["n"])]),
    ],
    "A": [
        ("${m}\\in A$", "", "A", [lambda m, e: m in e["A"]]),
        ("${m}+1\\notin A$", " Moreover, ${m}>2$.", "A", [lambda m, e: m + 1 not in e["A"], lambda m, e: m > 2]),
    ],
    "set": [
        ("$4\\in {m}$", "", "", [lambda s, e: 4 in s]),
        ("$5\\in {m}$", " If $2\\in {m}$, then $4\\in {m}$.", "", [lambda s, e: 5 in s, lambda s, e: 2 not in s or 4 in s]),
    ],
}
# (`i` is the `n` of such a claim, which introduces it anew)
FAMILY_CLAIMS = [
    ("${m1}\\ge2$", "", [lambda f, e: f(1) >= 2]),
    ("${m}\\ge2$ for every integer $n\\ge1$", "i", [lambda f, e: f(e["i"]) >= 2]),
    ("${m}\\le {m+1}$ for every integer $n\\ge1$", "i", [lambda f, e: f(e["i"]) <= f(e["i"] + 1)]),
    ("${m2}\\ne {m3}$", "", [lambda f, e: f(2) != f(3)]),
]

# An object of a text: its symbol, the kind, the letters that it depends on, its meaning, and what its description assumes of the letters
Object = collections.namedtuple("Object", "symbol kind on means assumed", defaults=(lambda e: True,))
# A theorem with its objects, what it says of each letter, and its claims: (the letters in front, the meaning for the values of the letters
# and the objects). Without objects it has no clear meaning.
Case = collections.namedtuple("Case", "text objects says claims", defaults=([], {}, []))


def fill(form, **names):
    """A form with its slots, and with the full stop or the comma behind a display in the display."""
    for k, v in names.items():
        form = form.replace("{" + k + "}", v)
    return re.sub(r" \\\]([.,]?)", r"\1 \\]", form)


def both(p, q):
    return lambda x, e: p(x, e) and q(x, e)


# (the condition on `K` with its link, the letter of the text that it names, its meaning)
LINKED = [
    (form.replace("{}", words.strip("$") if "\\[" in form else words), letter, means)
    for words, link, letter, means in CONDITIONS
    for form in LINKS[link]
]


def some(n, *choices):
    """Every n-th element of the product, evenly spread: each pair of choices is there."""
    for picks in itertools.product(*map(enumerate, choices)):
        if sum(i for i, _ in picks) % n == 0:
            yield [x for _, x in picks]


def fits(noun, words):
    """`not divisible by $3$` says nothing clear of numbers that are not whole."""
    return "not divisible" not in words or not any(noun(x, {"n": 12, "A": D}) for x in D if not whole(x))


class Texts:
    """The theorems, with the parts that a description does not depend on in turn."""

    def __init__(self):
        self.turn = collections.Counter()

    def next(self, name, choices):
        self.turn[name] += 1
        return choices[(self.turn[name] - 1) % len(choices)]

    def opening(self):
        return self.next("opening", OPENINGS)

    def condition(self, noun):
        """The next condition that says something clear of the noun"""
        while not fits(noun, (found := self.next("condition", LINKED))[0]):
            pass
        return found

    def case(self, opening, kind, description, on, means, front="", assumed=lambda e: True):
        """A theorem about the object with this description. `on`: the letters of the text that it names; `front`: a sentence before it;
        `assumed`: a condition on them that the description has."""
        symbol = "S" if kind == "set" else self.next("symbol", SYMBOLS)
        name = plain(symbol)
        says, text = {}, front
        for letter in on:
            words, is_ = self.next("before " + letter, BEFORE[letter])
            says[letter] = lambda e, letter=letter, is_=is_: is_(e[letter])
            text += words
        about = "set" if kind == "set" else on[-1] if on else ""
        claim, more, names, meanings = self.next("claims " + about, CLAIMS[about])
        if opening.endswith("Then {C}."):
            opening += more
        else:
            meanings = meanings[:1]
        if names == "j":
            says["j"] = lambda e: True
        here = [*on, *(["j"] if names == "j" else [])]
        claims = [(here, lambda e, holds=holds: not assumed(e) or holds(e[name](*(e[x] for x in on)), e)) for holds in meanings]
        if kind == "set":
            opening = opening.replace("$b={m}+1$", "$b=2$")
        text += fill(opening, C=claim, D=description).replace("{m}", symbol)
        return Case(text, [Object(name, kind, on, means, assumed)], says, claims)


def named(noun, letter):
    """`divisor $k$ of $n$` for `divisor` and ` of $n$`"""
    return noun[0] + (f" ${letter}$" if letter else "") + noun[1]


def sentences():
    """The theorems"""
    texts = Texts()
    # every opening with every condition and link, about a letter of the description and about the object itself
    noun = NOUN["positive integer"]
    for opening, (words, on, means), own in itertools.product(OPENINGS, LINKED, ("k", "")):
        description = "the smallest " + named(noun, own) + words.replace("K", own or "{m}")
        yield texts.case(opening, "least", description, list(on), both(noun[4], means))
    # every opening with every noun, the conditions in turn
    for (the, kind), noun, own, opening in itertools.product(NUMBERS, NOUNS, ("k", ""), OPENINGS):
        words, on, means = texts.condition(noun[4])
        description = f"{the} {named(noun, own)}{words.replace('K', own or '{m}')}"
        yield texts.case(opening, kind, description, sorted({*on, *noun[3]}), both(noun[4], means))
    for (the, kind), (formula, name, is_), opening in itertools.product(NUMBERS, FORMULAS, OPENINGS):
        words, on, means = texts.condition(is_)
        yield texts.case(opening, kind, f"{the} {formula}{words}".replace("K", "k"), sorted({*on, *name}), both(is_, means))
    for _, (the, kind), noun, opening in itertools.product(range(2), MANY, NOUNS, OPENINGS):
        words, on, means = texts.condition(noun[4])
        description = f"{the} {noun[2]} $k${noun[1]}{words.replace('K', 'k').replace('that satisfies', 'that satisfy')}"
        yield texts.case(opening, kind, description, sorted({*on, *noun[3]}), both(noun[4], means))
    # conditions without a letter
    for (the, kind), noun, (words, on, means) in some(2, NUMBERS + MANY, NOUNS, NAMELESS):
        if not fits(noun[4], words) or (the, kind) in MANY and "whose" in words:
            continue
        description = f"{the} {named(noun, '')}{words}"
        if (the, kind) in MANY:
            description = f"{the} {noun[2]}{noun[1]}{words.replace('that is ', 'that are ').replace('divides', 'divide')}"
        yield texts.case(texts.opening(), kind, description, sorted({*on, *noun[3]}), both(noun[4], means))
    # numbers of a form
    nouns = [NOUN[x] for x in ("integer", "real number", "positive integer", "prime")]
    for opening, (the, kind), noun, (form, on, values) in some(5, OPENINGS, NUMBERS[::3] + MANY, nouns, FORMS):
        description = f"{the} {noun[2] if (the, kind) in MANY else noun[0]} of the form {form}"
        yield texts.case(opening, kind, description, list(on), both(noun[4], lambda x, e, values=values: x in values(e)))
    # the letter of the description stands for something else before it
    noun = NOUN["positive integer"]
    for (words, on, means), (the, kind) in itertools.product(LINKED, NUMBERS[::3]):
        description = f"{the} {named(noun, 'k')}{words.replace('K', 'k')}"
        yield texts.case(texts.opening(), kind, description, list(on), both(noun[4], means), "Let $k>7$ be an integer. ")
    yield from families(texts)
    yield from assumptions(texts)
    yield from hypotheses(texts)
    yield from chains()
    yield from unclear(texts)


def families(texts):
    """`For an integer $n\\ge1$, let $m_n$ be …`"""
    says = {x: lambda e, x=x: whole(e[x]) and e[x] >= 1 for x in "ni"}
    unsaid = {**says, "n": lambda e: e["n"] >= 1 if whole(e["n"]) else None}  # (`For $n\\ge1$` does not say that `n` is an integer)
    nouns = NOUN["positive integer"], NOUN["prime"], NOUN["positive divisor"]
    for opening, symbol, own, (the, kind), noun, (words, on, means) in some(7, FAMILY, ("m_n", "m(n)"), ("k", ""), NUMBERS[::3], nouns, LINKED):
        if not on and not noun[3]:
            continue
        description = f"{the} {named(noun, own)}{words.replace('K', own or symbol)}"
        claim, names, meanings = texts.next("family", FAMILY_CLAIMS)
        for x in ("1", "2", "3", "+1"):
            index = "{n+1}" if x == "+1" else x
            claim = claim.replace("{m" + x + "}", symbol.replace("n", index if "_" in symbol else index.strip("{}")))
        text = fill(opening, C=claim, D=description).replace("{m}", symbol)
        claims = [(list(names), lambda e, holds=holds: holds(e["m"], e)) for holds in meanings]
        yield Case(text, [Object("m", kind, ["n"], both(noun[4], means))], says if "integer" in opening else unsaid, claims)


ASSUMED = [
    ("$n>4$", lambda e: e["n"] > 4),
    ("$n^2>10$", lambda e: e["n"] ** 2 > 10),
    ("$n>1$ and $n\\ne6$", lambda e: e["n"] > 1 and e["n"] != 6),
]


def assumptions(texts):
    """`the smallest divisor of $n$ with $n>4$`: the condition is about `n` alone, which the description takes from the text"""
    for opening, (the, kind), noun, (words, is_), link, own in some(
        3, OPENINGS, NUMBERS[::3], (NOUN["divisor"], NOUN["positive divisor"]), ASSUMED, LINKS["formulas"][:4], ("k", "")
    ):
        description = f"{the} {named(noun, own)}{link.format(words)}"
        yield texts.case(opening, kind, description, ["n"], noun[4], assumed=is_)


def hypotheses(texts):
    """`Suppose that $m$ is the only multiple of $3$ with …`: the reading can say it in front of the claims, without a definition"""
    openings = [x for x in OPENINGS if x.startswith(("Suppose", "Assume", "If"))]
    nouns = [noun for noun in NOUNS if "$" in noun[1]]
    for opening, noun, (words, on, means) in some(4, openings, nouns, LINKED):
        if fits(noun[4], words):
            description = f"the only {named(noun, '')}{words.replace('K', '{m}')}"
            yield texts.case(opening, "unique", description, sorted({*on, *noun[3]}), both(noun[4], means))


def chains():
    """Two objects, the second one described with the first one"""

    def fit(x, name):
        return whole(x) and (x > 0 or "positive" not in name)

    first = [("the smallest positive integer", "least"), ("the largest integer", "greatest")]
    second = [("the largest integer", "greatest"), ("the smallest positive integer", "least"), ("the number of positive integers", "count")]
    openings = [
        "Let $m$ be {D}, and let $l$ be {E}. Then {C}.",
        "Let $m$ be {D} and let $l$ be {E}. Then {C}.",
        "Let $m$ be {D}. Let $l$ be {E}. Then {C}.",
        "Let $m$ be {D}. Denote by $l$ {E}. Then {C}.",
        "Let $m$ be {D}. If $l$ is {E}, then {C}.",
        "Let $m$ be {D}. Then {C}, where $l$ is {E}.",
    ]
    relations = [("$K<m$", lambda x, m: x < m), ("$K^2>m$", lambda x, m: x * x > m), ("$K$ divides $m$", divides)]
    for opening, (one, k1), (two, k2), (words, link, on, means), (relation, is_), (a, b) in some(
        2, openings, first, second, CONDITIONS[:1] + CONDITIONS[3:4] + CONDITIONS[9:12], relations, (("k", "k"), ("k", "i"), ("", "k"), ("k", ""))
    ):
        if k2 == "count" and not b:
            continue
        text = fill(
            opening,
            D=f"{one}{f' ${a}$' if a else ''} such that {words.replace('K', a or 'm')}",
            E=f"{two}{f' ${b}$' if b else ''} such that {relation.replace('K', b or 'l')}",
            C="$l<m$",
        )
        objects = [
            Object("m", k1, [], lambda x, e, one=one, means=means: fit(x, one) and means(x, e)),
            Object("l", k2, [], lambda x, e, two=two, is_=is_: fit(x, two) and is_(x, e["m"]())),
        ]
        yield Case(text, objects, {}, [([], lambda e: e["l"]() < e["m"]())])


def unclear(texts):
    """Sentences without a clear meaning"""
    before = ["Let $n$ be an integer. ", "Let $n>3$ be an integer. "]
    nouns = NOUN["positive integer"], NOUN["prime"], NOUN["multiple"]
    # the condition names nothing of the description
    for opening, (the, kind), noun, (words, _), link, own in some(
        8, OPENINGS, [*NUMBERS[::3], *MANY[1:]], nouns, ASSUMED[:2], LINKS["formula"][:4], ("k", "")
    ):
        many = kind in ("count", "set")
        description = f"{the} {named((noun[2], noun[1]) if many else noun, own)}{link.format(words)}"
        text = fill(opening, C="$n>2$" if kind == "set" else "${m}\\le n$", D=description)
        yield Case(texts.next("n", before) + text.replace("{m}", "S" if kind == "set" else "m"))
    # the letter of a form
    for opening, (the, _), noun, form in some(3, OPENINGS, NUMBERS[::3], ("integer", "real number"), VAGUE):
        yield Case(fill(opening, C="$m>2$", D=f"{the} {noun} of the form {form}", m="m"))
    # the number of the objects in their condition
    for opening, noun, (words, link, on, _) in some(2, OPENINGS, nouns[:2], CONDITIONS[:10]):
        description = f"the number of {noun[2]}{LINKS[link][0].format(words.replace('K', 'm'))}"
        yield Case((before[0] if on else "") + fill(opening, C="$m\\ge1$", D=description, m="m"))
    # `and` next to `or`
    mixed = ["$K>3$ and $K$ is even or $K>7$", "$K>3$ or $K$ is even and $K<7$"]
    for opening, (the, _), words, own in itertools.product(OPENINGS, NUMBERS[::3], mixed, ("k", "")):
        description = f"{the} {named(nouns[0], own)} such that {words.replace('K', own or 'm')}"
        yield Case(fill(opening, C="$m>2$", D=description, m="m"))
    # a claim with the letter of the description, in a sentence behind it
    behind = [x for x in OPENINGS if x.endswith("Then {C}.")]
    for opening, (the, _), (words, _, _), claim in some(8, behind, NUMBERS[::3], [c for c in LINKED if not c[1]], ("$k>3$", "$m=k$")):
        yield Case(fill(opening, C=claim, D=f"{the} {named(nouns[0], 'k')}{words.replace('K', 'k')}", m="m"))


# ---- the comparison
CHANCES = range(len(D))


@functools.lru_cache(None)
def chance(name, kind, n):
    """An object as some number, or some set, for each value of what it depends on: with `n` in `CHANCES` it is each of them (the numbers of
    values are primes)."""
    values = SETS if kind == "set" else D

    @functools.lru_cache(None)
    def value(*on):
        start = zlib.crc32(repr([name, *(sorted(x) if isinstance(x, frozenset) else float(x) for x in on)]).encode())
        return values[(start + n * (1 + start // 100 % (len(values) - 1))) % len(values)]

    return value


def choices(kinds):
    """The values of letters, by whether each of them is a set"""
    return itertools.product(*(SETS if s else FRONT for s in kinds))


def orders(names, found):
    """The names in the orders in which each of them is a set where the letter found there is one."""
    kinds = ["Prop" in T for _, T in found]
    return [o for o in itertools.permutations(names) if [x.isupper() for x in o] == kinds] if len(names) == len(found) else []


def at(values):
    """` for n=4, A={1, 5}`"""
    shown = ", ".join(f"{x}={set(sorted(y)) or '{}'}" if isinstance(y, frozenset) else f"{x}={y}" for x, y in values)
    return shown and " for " + shown


def differs(case, thing, parameters, kind, wanted):
    """The letters that a definition depends on, in its order, or what it says that the words do not"""
    if kind != thing.kind:
        return None, f"{thing.symbol} is the {kind} one, not the {thing.kind} one"
    known = {p[0] for p in parameters} | {o.symbol for o in case.objects if o is not thing}
    if other := {x for v, f in wanted for x in letters(f) if x != v and x not in known}:
        return None, f"{thing.symbol}: a condition names {', '.join(sorted(other))}"
    found = "it depends on other letters"
    for names in orders(thing.on, [p[:2] for p in parameters]):
        for n, values in itertools.product(CHANCES if len(case.objects) > 1 else [0], choices([x.isupper() for x in names])):
            e = dict(zip(names, values))
            others = {o.symbol: chance(o.symbol, o.kind, n) for o in case.objects if o is not thing}
            here = {**others, **{v: x for (v, _, _), x in zip(parameters, values)}}
            says = [case.says[x](e) for x in names]
            if None in says:
                continue
            if all(truth(c, here) for _, _, c in parameters if c) not in (all(says), all(says) and thing.assumed(e)):
                found = "the conditions" + at(e.items())
                break
            if not all(says):
                continue
            bad = next((x for v, f in wanted for x in D if truth(f, {**here, v: x}) != bool(thing.means(x, {**others, **e}))), None)
            if bad is not None:
                found = f"{thing.symbol}: the number {bad}" + at(e.items())
                break
        else:
            return names, None
    return None, found


@functools.lru_cache(None)
def turned(thing, order, on):
    """An object as a function of its letters in another order"""
    return thing if order == on else lambda *args: thing(*(args[order.index(x)] for x in on))


def without_idle(f):
    """A claim without the letters in front of it that nothing else names, if there is something of their kind: `∀x (0 < x ⇒ A)` says `A`."""
    if f[0] == "imp":
        return shared(("imp", f[1], without_idle(f[2])))
    if f[0] != "\\forall":
        return f
    _, v, T, h, b = f
    b = without_idle(b)
    idle = v not in letters(b) and (not h or letters(h) == (v,) and any(truth(h, {v: u}) for u in RANGES[T]))
    return b if idle else shared((*f[:4], b))


def front(f):
    """The letters in front of a claim"""
    return [(f[1], f[2])] + front(f[4]) if f[0] == "\\forall" else front(f[2]) if f[0] == "imp" else []


def said(f, values, e):
    """Whether a claim holds for these values of the letters in front of it"""
    values = iter(values)
    while f[0] in ("\\forall", "imp"):
        if f[0] == "imp":
            hypothesis, f = f[1], f[2]
        else:
            _, v, T, hypothesis, f = f
            e = {**e, v: next(values)}
            if T in ("\\mathbb{Z}", "\\mathbb{N}") and not truth(("num", T, ("var", v)), e):
                return True
        if hypothesis and not truth(hypothesis, e):
            return True
    return truth(f, e)


def misses(case, f, names, meaning, on):
    """Values for which a claim and its meaning differ, or None. `on`: what each object depends on, in the order of the reading"""
    f = without_idle(f)
    found = "it is about other letters"
    for order in orders(names, front(f)):
        for n, values in itertools.product(CHANCES, choices([x.isupper() for x in order])):
            things = {o.symbol: chance(o.symbol, o.kind, n) for o in case.objects}
            e = {**dict(zip(order, values)), **things}
            says = [case.says[x](e) for x in order]
            if None in says:
                continue
            wanted = not all(says) or bool(meaning(e))
            if said(f, values, {o.symbol: turned(things[o.symbol], on[o.symbol], tuple(o.on)) for o in case.objects}) != wanted:
                found = "a claim" + at(zip(order, values))
                break
        else:
            return None
    return found


def parsed(s, definition=False):
    r = Reader(s)
    f = r.value() if definition else r.whole()
    if r.peek() is not None:
        raise Bad("rest " + " ".join(r.t[r.i : r.i + 8]))
    return shared(f)


def in_front(claims, symbol):
    """An object that each claim defines itself, in front of what it says: the definition, and the claims without it"""
    definition, rest = None, []
    for f in claims:
        found = given(f)
        if not found or definition not in (None, found[0]):
            return None, claims
        definition, v, before, f = found
        here = tuple(("var", q[1]) for q in before)

        def put(t):
            if not isinstance(t, tuple):
                return t
            if t == ("var", v):
                return ("app", symbol, *here) if here else ("var", symbol)
            return ("app", symbol, *here, *map(put, t[2:])) if t[:2] == ("app", v) else tuple(map(put, t))

        f = put(f)
        for q in reversed(before):
            f = (*q[:4], f)
        rest.append(shared(f))
    return definition, rest


def given(f):
    """An object that a claim defines: the definition, its letter, the quantifiers of the letters that it depends on, and the claim about it. A
    set stands there as `∀S (∀y (S(y) ⇔ P(y)) ⇒ …)`, a number of objects as `∀x (x = #{y : P(y)} ⇒ …)`, and the only object as
    `∀x (P(x) ⇒ ∀y (P(y) ⇒ y = x) ⇒ …)`. The set may also stand in front of the letters that it depends on (`described`)."""
    before = []
    while f[0] == "\\forall":
        _, v, T, h, rest = f
        if "Prop" in T and (found := described(v, h, before, rest)):
            return found
        if h and h[0] == "\\forall" and h[4][0] == "iff" and h[4][1] == ("holds", ("app", v, ("var", h[1]))):
            return (depends(before), "set", ((h[1], h[4][2]),)), v, before, rest
        if h and h[:3] == ("rel", "=", ("var", v)) and h[3][0] == "count":
            return (depends(before), "count", (h[3][1:],)), v, before, rest
        before, f = [*before, f], rest
    for f in (f, one_by_one(f)):  # (`∀x (P(x) ∧ ∀y (P(y) ⇒ y = x) ∧ A ⇒ B)`: `A ⇒ B` is said of the only object)
        assumed = []
        while f[0] == "imp":
            assumed, f = [*assumed, f[1]], f[2]
            for q in before:
                own = functools.reduce(lambda a, b: ("and", a, b), [h for h in assumed if q[1] in letters(h) or not letters(h)], ranged(q))
                if found := extreme(q[1], own):
                    others = [o for o in before if o is not q]
                    for h in assumed:
                        if letters(h) and q[1] not in letters(h):  # (a condition on the last of the other letters)
                            *others, (k, *x, c, g) = others
                            others.append((k, *x, ("and", c, h) if c else h, g))
                    return (depends(others), *found), q[1], others, f
    return None


def one_by_one(f):
    """`A ∧ B ⇒ C` as `A ⇒ B ⇒ C`"""
    return functools.reduce(lambda b, a: ("imp", a, b), reversed(parts(f[1])), one_by_one(f[2])) if f[0] == "imp" else f


def described(v, h, before, f):
    """A set in front of the letters that it depends on, `∀S ∀n (∀y (S(y) ⇔ P(y)) ⇒ …)`: what `given` finds. Where `h` is `∀y (S(y) ⇒ y ∈ ℤ)`,
    the condition speaks of the whole numbers alone."""

    def holds(y):
        return "holds", ("app", v, ("var", y))

    integers = h and h[0] == "\\forall" and h[3:] == (holds(h[1]), ("num", "\\mathbb{Z}", ("var", h[1])))
    if h and not integers:
        return None
    while f[0] == "\\forall":
        before, f = [*before, f], f[4]
    assumed = []
    while f[0] == "imp":
        assumed, f = [*assumed, *parts(f[1])], f[2]
    T = "\\mathbb{Z}" if integers else "\\mathbb{R}"
    says = [a for a in assumed if a[0] == "\\forall" and a[2] == T and not a[3] and a[4][:2] == ("iff", holds(a[1]))]
    if len(says) != 1:
        return None
    y, means = says[0][1], says[0][4][2]
    condition = shared(("and", ("num", T, ("var", y)), means))
    names = {*letters(condition)} - {y}
    for q in reversed(before):
        if q[1] in names and q[3]:
            names |= {*letters(q[3])}
    own, others = [q for q in before if q[1] in names], [q for q in before if q[1] not in names]
    for a in reversed([a for a in assumed if a is not says[0]]):
        if own and {*letters(a)} <= names:  # (a condition on the letters that the set depends on)
            *start, (k, x, X, c, g) = own
            own = [*start, (k, x, X, shared(("and", c, a)) if c else a, g)]
        else:
            f = ("imp", a, f)
    for q in reversed(others):
        f = (*q[:4], f)
    return (depends(own), "set", ((y, condition),)), v, own, f


def depends(quantifiers):
    """The letters in front as the parameters of a definition"""
    return tuple((q[1], q[2] if "Prop" in q[2] else "\\mathbb{R}", ranged(q)) for q in quantifiers)


def headed(s):
    """The parameters of a definition as printed, `(x\\in T\\mapsto …)`, and its text behind them"""
    at, names = 0, []
    while m := re.compile(r"\((\w)\\in .*?\\mapsto ").match(s, at):
        at = m.end()
        names.append(m[1])
    return names, s[at:]


def second(case, texts, on):
    """What is wrong with the definition `b=2`, or with `b=m+1`: one more than `m` at the letters that it depends on, with what the text says of them"""
    if "$b=2$" in case.text:
        return "" if texts["b"] == "2" else "b is not 2"
    [thing], (names, value) = case.objects, headed(texts["b"])
    x = thing.symbol
    if value != x + (f"({','.join(names)})" if names else "") + "+1" + ")" * len(names):
        return f"b is not {x}+1"
    # (the parameters: those of a definition of `m` with them)
    order, error = differs(case, thing, *shared(parsed(texts["b"][: -len(value)] + headed(texts[x])[1], True)))
    return "b: " + error if error else "" if order == on[x] else "b takes its letters in another order"


def judge(case, report):
    """The kind of a report that reads the theorem, and what is wrong with it"""
    if any("reading" not in d for d in report["definitions"]):
        return "odd", "this checker does not print the values of definitions"
    try:
        claims = [without_idle(parsed(plain(c))) for c in report["claims"]]
        objects, on = {o.symbol: o for o in case.objects}, {}
        texts = {plain(d["symbol"])[:1]: plain(d["reading"]) for d in report["definitions"]}
        beside = {"b"} if "$b=" in case.text else set()
        if len(texts) < len(report["definitions"]) or set(texts) - set(objects) != beside:
            return "wrong", "it defines " + ", ".join(d["symbol"] for d in report["definitions"])
        definitions = {x: parsed(texts[x], True) for x in objects if x in texts}
        for x, thing in objects.items():
            if x not in definitions:
                definitions[x], claims = in_front(claims, x)
            if not definitions[x]:
                return "wrong", x + " is not defined"
            on[x], error = differs(case, thing, *shared(definitions[x]))
            if error:
                return "wrong", error
        if beside and (error := second(case, texts, on)):
            return "wrong", error
        if len(claims) != len(case.claims):
            return "wrong", f"{len(claims)} claims, not {len(case.claims)}"
        for f, (names, meaning) in zip(claims, case.claims):
            if error := misses(case, shared(f), names, meaning, on):
                return "wrong", error
        return "right", ""
    except (Bad, TypeError, ArithmeticError) as error:  # (a set where a number has to stand; `0` to a negative power)
        return "odd", str(error)


def test(read, part=slice(None)):
    cases = list({c.text: c for c in sentences()}.values())[part]
    for case, r in zip(cases, read([c.text for c in cases])):
        shown = [f"{d['name']} := {d.get('reading', '?')}" for d in r["definitions"]] + r["claims"]
        if not r["read"]:
            yield "unread", case.text, []
        elif not case.objects:
            yield "guess", case.text, shown
        else:
            kind, error = judge(case, r)
            yield kind, case.text, [error, *shown]
