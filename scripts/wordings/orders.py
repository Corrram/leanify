"""Statements with two quantifiers, one in the words of the subject and one in a range at the end: they hold in the order of the words.

`Every integer $x$ satisfies $x<y$ for some integer $y$.` has such a `y` for each `x`, `There is an integer $x$ satisfying $x<y$ for every
integer $y$.` one `x` for all the `y`. What several subjects have for some object, they have with one common object (`$a$ and $b$ are less
than $y$ for some integer $y$`). Each sentence is compared with its plain form, which has its phrases in front (`FIRST`, `RANGES`,
`TOGETHER`).

A range behind `not` can be meant in two ways: `$a$ is not less than $y$ for every integer $y$` says it of each `y`, or that it is not so for
all of them. Such a sentence must not be read (`NEGATED`)."""

import itertools

from .readings import compared

CTX = "Let $A$ and $B$ be sets of real numbers and let $a$, $b$ and $c$ be real numbers. "
# (singular, plural, article) of the first object `x` and of the second one `y`
NOUNS = [
    (("integer $x$", "integers $x$", "an"), ("integer $y$", "integers $y$", "an")),
    (("real number $x$", "real numbers $x$", "a"), ("integer $y>3$", "integers $y>3$", "an")),
    (("$x\\in A$", "$x\\in A$", ""), ("real number $y$", "real numbers $y$", "a")),
    (("element $x$ of $A$", "elements $x$ of $A$", "an"), ("$y\\in B$", "$y\\in B$", "")),
    (("positive integer $x$", "positive integers $x$", "a"), ("element $y$ of $B$", "elements $y$ of $B$", "an")),
    (("real number $x$ with $x>3$", "real numbers $x$ with $x>3$", "a"), ("$y>7$", "$y>7$", "")),
    (("$x\\in[0,1]$", "$x\\in[0,1]$", ""), ("prime $y$", "primes $y$", "a")),
    (("prime $x$", "primes $x$", "a"), ("integer $y$ with $y>3$", "integers $y$ with $y>3$", "an")),
]
# the words of the subject and the kind of the statement; `{V}` is the predicate of one object, `{W}` that of several
FIRST = [
    ("every {s} {V}", "all"),
    ("each {s} {V}", "all"),
    ("any {s} {V}", "all"),
    ("all {p} {W}", "all"),
    ("for every {s}, {x}", "all"),
    ("for all {p} we have {x}", "all"),
    ("some {s} {V}", "ex"),
    ("no {s} {V}", "no"),
    ("there is {a}{s} with {R}", "ex"),
    ("there is {a}{s} such that {R}", "ex"),
    ("there is {a}{s} satisfying {R}", "ex"),
    ("there is {a}{s} such that {x}", "ex"),
    ("there exists {a}{s} with {R}", "ex"),
    ("there exists {a}{s} satisfying {R}", "ex"),
    ("there are {p} with {R}", "ex"),
    ("there are {p} satisfying {R}", "ex"),
    ("there is no {s} with {R}", "no"),
    ("there is no {s} satisfying {R}", "no"),
    ("there is no {s} such that {x}", "no"),
    ("there are no {p} satisfying {R}", "no"),
    ("there is exactly one {s} satisfying {R}", "one"),
    ("there is a unique {s} with {R}", "one"),
    ("there are infinitely many {p} satisfying {R}", "many"),
    ("there are infinitely many {p} such that {x}", "many"),
]
# the predicates of one object and of several, the statement with the letter, and the relation as a formula
PREDICATES = [
    ("satisfies $x<y$", "satisfy $x<y$", "$x<y$", "$x<y$"),
    ("is less than $y$", "are less than $y$", "$x$ is less than $y$", "$x<y$"),
    ("satisfies $x^2\\ne y+7$", "satisfy $x^2\\ne y+7$", "$x^2\\ne y+7$", "$x^2\\ne y+7$"),
]
RANGES = [
    ("for every {s}", "all"),
    ("for each {s}", "all"),
    ("for any {s}", "all"),
    ("for all {p}", "all"),
    ("for some {s}", "ex"),
    ("for infinitely many {p}", "many"),
    ("for all sufficiently large {p}", "large"),
]
# `{F}`: the phrase with the statement under it, `{P}` its object
PLAIN = {
    "all": "for every {s}, {F}",
    "ex": "there is {a}{s} such that {F}",
    "no": "there is no {s} such that {F}",
    "one": "there is exactly one {s} such that {F}",
    "many": "there are infinitely many {p} such that {F}",
    "large": "for all sufficiently large {p}, {F}",
}
# where the statement stands, and where its plain form stands
PLACES = [
    ("{S}.", "{S}."),
    ("Then {s}.", "Then {s}."),
    ("If $1\\in A$, then {s}.", "If $1\\in A$, then {s}."),
    ("If {s}, then $1\\in A$.", "If {s}, then $1\\in A$."),
    ("Suppose that {s}. Then $1\\in A$.", "Suppose that {s}. Then $1\\in A$."),
    ("Then $1\\in A$ if and only if {s}.", "Then $1\\in A$ if and only if {s}."),
    ("Then {s} if and only if $1\\in A$.", "Then $1\\in A$ if and only if {s}."),
    ("Then {s} if $1\\in A$.", "If $1\\in A$, then {s}."),
    ("Then $1\\in A$ whenever {s}.", "If {s}, then $1\\in A$."),
    ("Then $1\\in A$ only if {s}.", "If $1\\in A$, then {s}."),
    ("Then $1\\in A$, and {s}.", "Then $1\\in A$. Then {s}."),
    ("Then {s}, and $1\\in A$.", "Then $1\\in A$. Then {s}."),
    ("Suppose that $1\\in A$ and that {s}. Then $1\\in B$.", "Suppose that $1\\in A$. Suppose that {s}. Then $1\\in B$."),
]
# (a phrase in front is about the whole sentence there: `For every integer $x$, $x<3$ if and only if $1\in A$.`)
WHOLE = ("Then {s} if and only if $1\\in A$.", "Then {s}, and $1\\in A$.")

# what several subjects have together, with the statement of the plain form about all of them
TOGETHER = [
    ("$a$ and $b$ are less than $y$", "$a<y$ and $b<y$"),
    ("$a^2$ and $b^2$ are less than $y$", "$a^2<y$ and $b^2<y$"),
    ("both $a$ and $b$ are less than $y$", "$a<y$ and $b<y$"),
    ("the numbers $a$ and $b$ are less than $y$", "$a<y$ and $b<y$"),
    ("$a$, $b$ and $c$ are less than $y$", "$a<y$, $b<y$ and $c<y$"),
    ("$a$ and $b$ are elements of $[0,y]$", "$a\\in[0,y]$ and $b\\in[0,y]$"),
    ("$a$ and $b$ belong to $[0,y]$", "$a\\in[0,y]$ and $b\\in[0,y]$"),
    ("$a<y$ and $b<y$", "$a<y$ and $b<y$"),
    ("$a$ is less than $y$ and $b$ is less than $y$", "$a<y$ and $b<y$"),
]
NEGATED = [
    "$a$ is not less than $y$",
    "$a$ does not belong to $[0,y]$",
    "$a$ is not an element of $[0,y]$",
    "$y$ is not in $A$",
    "$A$ does not contain $y$",
    "$y$ is not positive",
    "$y^2$ is not equal to $a$",
    "$a$ and $b$ are not less than $y$",
    "neither $a$ nor $b$ is less than $y$",
    "$a>0$ and $b$ is not less than $y$",
]


def fill(form, names):
    for k, v in names.items():
        form = form.replace("{" + k + "}", v)
    return form


def noun(np):
    s, p, a = np
    return {"s": s, "p": p, "a": a + " " if a else ""}


def put(place, s):
    return CTX + fill(place, {"S": s[:1].upper() + s[1:], "s": s})


def sentences():
    """(the theorem, its plain form, or None for a sentence that can be meant in two ways)"""
    for (place, plainly), (one, two), (first, kind), (V, W, x, R), (range_, last) in itertools.product(PLACES, NOUNS, FIRST, PREDICATES, RANGES):
        if "{x}" not in first and "{V}" not in first and "{W}" not in first and x != R:
            continue  # (the same sentence as with the relation as a formula)
        if first.startswith("for ") and place in WHOLE:
            continue
        words = fill(first, {**noun(one), "V": V, "W": W, "x": x, "R": R}) + " " + fill(range_, noun(two))
        inner = fill(PLAIN[last], {**noun(two), "F": "we have " + R if last == "all" else R})
        yield put(place, words), put(plainly, fill(PLAIN[kind], {**noun(one), "F": inner}))
    for (place, plainly), (_, two), (words, together), (range_, last) in itertools.product(PLACES, NOUNS, TOGETHER, RANGES):
        plain = fill(PLAIN[last], {**noun(two), "F": together})
        yield put(place, words + " " + fill(range_, noun(two))), put(plainly, plain)
    for (place, _), (_, two), words, (range_, last) in itertools.product(PLACES, NOUNS, NEGATED, RANGES):
        if range_ != "for any {s}":
            yield put(place, words + " " + fill(range_, noun(two))), None


def test(read, part=slice(None)):
    cases = list(sentences())[part]
    texts = sorted({t for c in cases for t in c if t})
    res = dict(zip(texts, read(texts)))
    for text, plain in cases:
        r = res[text]
        if plain is None:
            yield "guess" if r["read"] else "unread", text, r["claims"]
        elif not r["read"]:
            yield "unread", text, []
        elif not res[plain]["read"]:
            yield "alone", text, [r["claims"], "the plain form is not read:", plain]
        else:
            yield compared(r["claims"], res[plain]["claims"]), text, [r["claims"], "the plain form:", res[plain]["claims"]]
