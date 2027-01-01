"""Quantifier phrases before and after a statement: every determiner, noun phrase and joint, in four places of a theorem.

Each sentence is compared with its plain form (`for every …, …`, `there is … such that …`): the readings have to be the same."""

import itertools

CTX = "Let $A$ be a set of real numbers. "
# (singular noun phrase, plural noun phrase, article, statement about the letter, the phrase of the plain form where it is another)
NP = [
    ("integer $n$", "integers $n$", "an", "$n^2\\neq 7$"),
    ("integer $n>3$", "integers $n>3$", "an", "$n^2\\neq 7$"),
    ("integer $n\\in[1,10]$", "integers $n\\in[1,10]$", "an", "$n^2\\neq 7$"),
    ("positive integer $n$", "positive integers $n$", "a", "$n^2\\neq 7$"),
    ("real number $x$", "real numbers $x$", "a", "$x^2\\neq 7$"),
    ("real number $x>3$", "real numbers $x>3$", "a", "$x^2\\neq 7$"),
    ("real number $x$ with $x>3$", "real numbers $x$ with $x>3$", "a", "$x^2\\neq 7$"),
    ("prime $p$", "primes $p$", "a", "$p^2\\neq 7$"),
    ("element $x$ of $A$", "elements $x$ of $A$", "an", "$x^2\\neq 7$"),
    ("continuous function $f$", "continuous functions $f$", "a", "$f(1)\\neq 7$"),
    ("subset $B$ of $A$", "subsets $B$ of $A$", "a", "$1\\notin B$"),
    ("$x\\in A$", "$x\\in A$", "", "$x^2\\neq 7$"),
    ("$x>3$", "$x>3$", "", "$x^2\\neq 7$"),
    ("$x\\in\\mathbb{R}$", "$x\\in\\mathbb{R}$", "", "$x^2\\neq 7$"),
    ("integer $n$ divisible by $3$", "integers $n$ divisible by $3$", "an", "$n^2\\neq 7$"),
    ("$x$ in $A$", "$x$ in $A$", "", "$x^2\\neq 7$", "$x\\in A$"),
    ("integer $n$ in the interval $[1,10]$", "integers $n$ in the interval $[1,10]$", "an", "$n^2\\neq 7$", "integer $n\\in[1,10]$"),
    ("real number $x$ in the open interval $(3,9)$", "real numbers $x$ in the open interval $(3,9)$", "a", "$x^2\\neq 7$", "real number $x\\in(3,9)$"),
]
ALL = [
    ("For every", "s"),
    ("For each", "s"),
    ("For any", "s"),
    ("For all", "p"),
    ("Given any", "s"),
    ("Given", "a"),
    ("For an arbitrary", "n"),
    ("For arbitrary", "p"),
    ("For any given", "s"),
    ("For every single", "s"),
]
EX = [
    ("For some", "s"),
    ("For at least one", "s"),
    ("For a suitable", "n"),
    ("For a certain", "n"),
    ("For some suitable", "s"),
    ("For one", "s"),
    ("For some", "p"),
]
# (`For $x=-1$ we have …`: the values of the letter, and the places of the equation)
VALUES = ["3", "-1", "\\frac12", "\\sqrt2", "2c", "c+1", "-c"]
AT = [
    "For $x={v}$ we have {s}.",
    "For $x={v}$, {s}.",
    "When $x={v}$, we have {s}.",
    "Then {s} for $x={v}$.",
    "Then {s} when $x={v}$.",
    "Then {s} whenever $x={v}$.",
    "Then {s} if $x={v}$.",
    "Then {s} for every $x\\in\\{{{v}\\}}$.",
]
JOIN = [", ", " we have ", ", we have ", ", it holds that ", ", one has ", ", we have that "]


def phrase(np, k):
    s, p, art = np[:3]
    if k == "s":
        return s
    if k == "p":
        return p
    if k == "n":
        return None if art == "" else s
    if k == "a":
        return s if art == "" else art + " " + s


def cap(s):
    return s[:1].upper() + s[1:]


def low(s):
    return s[:1].lower() + s[1:]


def plain(q, np, place):
    art, st = np[2:4]
    s = np[4] if len(np) > 4 else np[0]
    body = ("for every " + s + ", " + st) if q == "all" else ("there is " + (art + " " if art else "") + s + " such that " + st)
    return put(place, body)


def put(place, body):
    if place == "claim":
        return CTX + cap(body) + "."
    if place == "then":
        return CTX + "Then " + body + "."
    if place == "suppose":
        return CTX + "Suppose that " + body + ". Then $1\\in A$." if "$A$" in body or "A$" in body else None
    if place == "only":
        return CTX + "Then $2\\in A$ if and only if " + body + "."


def sentences():
    """(the theorem, its plain form)"""
    for q, D in (("all", ALL), ("ex", EX)):
        for (d, k), np in itertools.product(D, NP):
            ph = phrase(np, k)
            if ph is None:
                continue
            for where in ("claim", "then", "suppose", "only"):
                pl = plain(q, np, where)
                if pl is None:
                    continue
                for j in JOIN:
                    yield put(where, (low(d) if where != "claim" else d) + " " + ph + j + np[3]), pl
                yield put(where, np[3] + " " + low(d) + " " + ph), pl
    for v, at in itertools.product(VALUES, AT):
        front = "Let $c$ and $x$ be real numbers. "
        yield front + at.format(v=v, s="$x^2\\neq 7$"), front + "If $x=" + v + "$, then $x^2\\neq 7$."


def test(read, part=slice(None)):
    cases = [c for c in sentences() if c[0]][part]
    texts = sorted({t for c in cases for t in c})
    res = dict(zip(texts, read(texts)))
    for text, pl in cases:
        r, p = res[text], res[pl]
        kind = "unread" if not r["read"] else "alone" if not p["read"] else "right" if r["claims"] == p["claims"] else "wrong"
        yield kind, text, [r["claims"], "the plain form:", p["claims"]]
