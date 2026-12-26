"""A statement about the objects of a kind, and a second one that names none of them: the second one says what it says alone.

`Every element of $A$ is positive, and $B$ is not empty.` makes two claims. If the second one stood under the quantifier, it would say nothing where `A` is
empty, and after `no element $x$ of $A$ satisfies $x>0$` the negation would be about both. Each sentence is compared with its two statements, each a
sentence of its own and the first one in its plain form. The second statement may bind the letter of the first one again.

A statement between the two can name the object (`Every element $x$ of $A$ is positive if $x<9$, and $B$ is not empty.`, `BETWEEN`): the last one still says
what it says alone.

A name with an index or an accent is a letter of its own: `every $x\\in A$ is positive, and $x_0>1$` says of `x_0` what it says of `b` in the same place
(`marked`).

After `such that` the conditions go on (`there is no $x\\in A$ such that $x>0$ and $B$ is not empty`), and `satisfies $x>0$ and $1\\in B$` has two objects:
such sentences are not here. What a phrase in front says, it says of the whole sentence (`for every $x\\in A$, $x>0$, and $1\\in B$`)."""

import itertools
import re

from .readings import agree, mk, tree

CTX = "Let $A$ and $B$ be sets of real numbers and let $b$ be a real number. "
# (singular, plural, article): with a letter, and without one
NAMED = [
    ("integer $x$", "integers $x$", "an "),
    ("$x\\in A$", "$x\\in A$", ""),
    ("element $x$ of $A$", "elements $x$ of $A$", "an "),
    ("real number $x$ with $x>3$", "real numbers $x$ with $x>3$", "a "),
    ("positive integer $x$", "positive integers $x$", "a "),
    ("$x\\in A$ with $x>3$", "$x\\in A$ with $x>3$", ""),
]
NAMELESS = [("element of $A$", "elements of $A$", "an "), ("integer", "integers", "an "), ("element of $A$ greater than $3$", "elements of $A$ greater than $3$", "an ")]
# the predicate of one object and of several, and the statement with the letter
PREDICATES = [
    ("satisfies $x>0$", "satisfy $x>0$", "$x>0$"),
    ("is positive", "are positive", "$x$ is positive"),
    ("is less than $b$", "are less than $b$", "$x$ is less than $b$"),
    ("belongs to $B$", "belong to $B$", "$x$ belongs to $B$"),
    ("is not an integer", "are not integers", "$x$ is not an integer"),
]
# the first statement, and its plain form
FIRST = [
    ("every {s} {V}", "for every {s}, {x}"),
    ("each {s} {V}", "for every {s}, {x}"),
    ("any {s} {V}", "for every {s}, {x}"),
    ("all {p} {W}", "for every {s}, {x}"),
    ("no {s} {V}", "there is no {s} such that {x}"),
    ("some {s} {V}", "there is {a}{s} such that {x}"),
    ("{x} for every {s}", "for every {s}, {x}"),
    ("{x} for all {p}", "for every {s}, {x}"),
    ("{x} for some {s}", "there is {a}{s} such that {x}"),
    ("there is {a}{s} such that {x}", "there is {a}{s} such that {x}"),
    ("there is no {s} such that {x}", "there is no {s} such that {x}"),
    ("there is {a}{s} satisfying {x}", "there is {a}{s} such that {x}"),
    ("there is no {s} satisfying {x}", "there is no {s} such that {x}"),
    ("there is {a}{s} with {x}", "there is {a}{s} such that {x}"),
    ("there is no {s} with {x}", "there is no {s} such that {x}"),
    ("there are infinitely many {p} with {x}", "there are infinitely many {p} such that {x}"),
]
JOINED = [", and ", " and ", ", but ", ", so ", "; ", ", hence ", ", or ", " or "]
SECOND = [
    "$B$ is not empty", "$1\\in B$", "$b>1$", "$b$ is an integer", "every $y\\in B$ is negative", "there is $y\\in B$ with $y<0$",
    "no element of $B$ is negative", "every $x\\in B$ is negative", "there is $x\\in B$ with $x<0$",
]
# a statement about the object behind the first one, and both in their plain form
BETWEEN = [
    (" if $x<9$", "if $x<9$, then {x}"),
    (" whenever $x<9$", "if $x<9$, then {x}"),
    (" if and only if $x<9$", "{x} if and only if $x<9$"),
    (" and $x<9$", "{x} and $x<9$"),
    (" or $x<9$", "{x} or $x<9$"),
    (", and $x<9$", "{x} and $x<9$"),
    (" for all real numbers $y$ with $y>x$", "for all real numbers $y$ with $y>x$, {x}"),
    (" for some real number $y$ with $y>x$", "there is a real number $y$ with $y>x$ such that {x}"),
]
# the conclusion names all letters: a hypothesis about others is none of it
GOAL = "$b\\in A\\cap B$"
# names that have the letter `x` and are not `x`
MARKED = ["x_0", "\\bar x"]
# the sentence with both statements, and the two statements
PLACES = [
    ("Then {b}.", "Then {1}. Then {2}."),
    ("If {b}, then " + GOAL + ".", "Suppose that {1}. Suppose that {2}. Then " + GOAL + "."),
    ("Suppose that {b}. Then " + GOAL + ".", "Suppose that {1}. Suppose that {2}. Then " + GOAL + "."),
    ("If $b>7$, then {b}.", "If $b>7$, then {1}. If $b>7$, then {2}."),
]


def fill(form, names):
    for k, v in names.items():
        form = form.replace("{" + k + "}", v)
    return form


def plainly_said(form, names):
    """A plain form, in which `with $x>3$ such that` is one condition."""
    return fill(form, names).replace(" with $x>3$ such that ", " such that $x>3$ and ")


def between():
    """The same as `sentences`, for a statement about the object between the two"""
    for (place, plainly), (first, simple), (V, W, x), (s, p, a), (more, both) in itertools.product(PLACES, FIRST[:4], PREDICATES, NAMED, BETWEEN):
        if first.startswith("any ") and place.startswith("If {b}"):
            continue
        # (a condition in front of a condition, and the letter `y` of the second statement)
        if "$y" in more:
            V, W, x = (t.replace("$x>0$", "$x<y$").replace("$b$", "$y$") for t in (V, W, x))
            if "y" not in x:
                continue
        one = fill(first, {"s": s, "p": p, "a": a, "V": V, "W": W, "x": x}) + more
        plain = plainly_said(simple, {"s": s, "p": p, "a": a, "x": fill(both, {"x": x})})
        for joined, two in itertools.product([", and ", ", but ", ", so ", "; "], SECOND):
            if joined != ", and " and place != "Then {b}." or "y" in more and "y" in two:
                continue
            yield CTX + place.replace("{b}", one + joined + two), [CTX + plainly.replace("{1}", plain).replace("{2}", two)], False


def sentences():
    """(the theorem, theorems with its two statements, whether these are hypotheses there)"""
    for (place, plainly), (first, simple), (V, W, x), (s, p, a) in itertools.product(PLACES, FIRST, PREDICATES, NAMED + NAMELESS):
        letter = "$x" in s
        if not letter and ("$x" in first or "{x}" in first or "$x" in V):
            continue
        if ("satisfying" in first or "with {x}" in first) and x != "$x>0$" or "with" in s and "with {x}" in first:
            continue
        if first.startswith("any ") and place.startswith("If {b}"):
            continue  # (`if any $x\in A$ is positive`: if there is one)
        one = fill(first, {"s": s, "p": p, "a": a, "V": V, "W": W, "x": x})
        if letter:
            np = {"s": s, "p": p, "a": a}
        else:  # the letter behind the noun
            n, dot, rest = s.partition(" ")
            np = {"s": n + " $x$" + dot + rest, "p": "", "a": a}
        plain = plainly_said(simple, {**np, "x": x})
        for joined, two in itertools.product(JOINED, SECOND):
            if joined in (", but ", ", so ", "; ", ", hence ") and place != "Then {b}.":
                continue
            formula = two in ("$1\\in B$", "$b>1$")
            if joined in (" and ", " or ") and ("such that" in first or formula and (one.endswith("$x>0$"))):
                continue
            if "or" in joined:
                # (`F or G` as a hypothesis: two claims; as a claim: what the two hypotheses say)
                alone = [CTX + "If " + c + ", then " + GOAL + "." for c in (plain, two, "$b>7$")]
                yield CTX + place.replace("{b}", one + joined + two), alone[:3 if place.startswith("If $b>7$") else 2], GOAL not in place
            else:
                yield CTX + place.replace("{b}", one + joined + two), [CTX + plainly.replace("{1}", plain).replace("{2}", two)], False


def marked():
    """A part of these sentences with `x_0` or `\\bar x` in the place of `b`, and the same sentence with `b`"""
    texts = [t for t, _, _ in itertools.chain(sentences(), between()) if re.search(r"\$b[>$ ]", t[len(CTX) :].replace(GOAL, ""))][::9]
    for i, text in enumerate(texts):
        yield re.sub(r"\bb\b", lambda m: MARKED[i % len(MARKED)], text), text


def hypothesis(claims):
    """The hypothesis in the reading of `If F, then $b\\in A\\cap B$.`, and the quantifiers in front of it."""
    front, t = [], tree(claims[0])
    while t[0] == "all":
        front, t = front + [t[1]], t[2]
    return front, mk(t[1])


def either(readings):
    """The claim `F or G` from the readings of `If F, then …` and `If G, then …`; with a third one, `If H, then F or G`."""
    parts = [hypothesis(r) for r in readings]
    t = ("or", frozenset(u for _, u in parts[:2]))
    if parts[2:]:
        t = ("imp", frozenset([parts[2][1]]), t)
    for T in reversed(parts[0][0]):
        t = ("all", T, t)
    return [t]


def test(read, every=1):
    cases = [*sentences(), *between()][::every]
    names = list(marked())[::every]
    texts = sorted({t for text, plains, _ in cases for t in [text] + plains} | {t for both in names for t in both})
    res = dict(zip(texts, read(texts)))
    for text, plains, claim in cases:
        r = res[text]
        if not r["read"]:
            yield "unread", text, []
        elif not all(res[p]["read"] for p in plains):
            yield "alone", text, [r["claims"], "the two statements are not read:", plains]
        else:
            alone = [res[p]["claims"] for p in plains]
            goal = either(alone) if claim else [c for cs in alone for c in cs]
            yield "right" if agree(r["claims"], goal) else "wrong", text, [r["claims"], "the two statements:", alone]
    for text, plain in names:
        r, p = res[text], res[plain]
        kind = "unread" if not (r["read"] and p["read"]) else "right" if agree(r["claims"], p["claims"]) else "wrong"
        yield kind, text, [r["claims"], "the same with `b`:", p["claims"]]
