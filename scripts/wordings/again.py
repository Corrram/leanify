"""A letter in force that a phrase of the sentence introduces again.

The result (`Let $x$ be a real number.`) has introduced a letter, and a range behind one of two statements (`RANGES`), the subject of one of them
(`SUBJECTS`) or `there is` (`OBJECTS`) introduces it again: `$f(x)>0$, and $f(x)>1$ for all $x\\in A$`. A comma parts the statements, and the first one
is about the letter of the result: the plain form has another letter in the phrase. Without a comma, or before `or`, the words do not say which letter
the first statement is about, and a reading is a guess. So it is where the front of the sentence has introduced the letter: `For every real number $x$, …`.
A statement behind the phrase that names the letter, `$f(x)>1$ for all $x\\in A$, and hence $f(x)>0$`, can be about the new one or about that of the result,
whatever joins the two. What the words `such that` and `satisfies` govern is about the new letter: `every $x\\in A$ satisfies $f(x)>1$ or $f(x)>0$`.
A single condition in front whose subject has the letter is a statement of its own: `If every $x\\in A$ is positive, then $f(x)>0$` is about the letter of the
result.

A condition about a letter in force and a new one (`CONDITIONS`): `if $x$ and $y$ are integers` says of `x` that it is an integer, and introduces `y`.
What the result and the sentence have said of `x` still holds, also where the words say nothing new of it (`real numbers`).

An assumption with a range of its own (`ASSUMED`, `$f(x)>0$ for all $x>0$`), and a sentence before or behind it that introduces its letter (`BEHIND`,
`Let $x$ be a prime number.`) or binds it in a claim (`CLAIMED`, `If $x$ is an integer, then …`): the letter of the range is another one. The plain form has another
letter in the assumption."""

import itertools
import re

from . import pairs
from .readings import needed

SAY = "Let $A$ be a set of real numbers. Let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be a function. Let $b$ be a real number. "
RESULT = "Let $x$ be a real number. "
# (what stands around the two statements)
PLACES = ["Then {}.", "Suppose that {}. Then $f(x+b)\\in A$.", "If {}, then $f(x+b)\\in A$."]
OTHERS = ["$f(x)>0$", "$x\\in A$", "$x+b>0$", "$x$ is positive"]
SAID = ["$f(x)>1$", "$x>b$", "$x$ is negative"]
RANGES = [
    "for all $x\\in A$",
    "for every $x\\in A$",
    "for each $x\\in A$",
    "for every real number $x$",
    "for all integers $x$",
    "for every $x\\in A$ with $x>2$",
    "for some $x\\in A$",
]
# (a statement, and whether `and` and `or` behind it go on with what is said of its object: always, before a formula, or never)
SUBJECTS = [
    ("every $x\\in A$ is positive", "never"),
    ("every $x\\in A$ satisfies $f(x)>1$", "formula"),
    ("each integer $x$ satisfies $f(x)>1$", "formula"),
    ("no $x\\in A$ is negative", "never"),
    ("no $x\\in A$ satisfies $f(x)>1$", "formula"),
]
OBJECTS = [
    ("there is $x\\in A$ such that $f(x)>1$", "always"),
    ("there is a real number $x$ such that $f(x)>1$", "always"),
    ("there is $x\\in A$ with $f(x)>1$", "formula"),
    ("there is no $x\\in A$ with $f(x)>1$", "formula"),
]
OPEN = [" if ", " whenever ", " only if ", " if and only if ", " and ", " or ", " implies ", " unless ", " and hence ", " but ", " provided that ", ", or "]
PARTED = [", and ", ", but ", ", if ", ", if and only if ", ", provided that ", ", so "]

# (the front of the sentence, whether it is a sentence of its own, the conditions that say nothing new of `x` after it, `are real numbers` aside)
FRONTS = [
    ("For all $x\\in A$", False, []),
    ("For every $x\\in A$", False, []),
    ("For every integer $x\\ge5$", False, []),
    ("Let $x\\in A$.", True, []),
    ("Let $x>7$ be a real number.", True, []),
    ("Let $x$ be an integer with $x>7$.", True, ["are integers"]),
    ("Let $x$ be an even integer.", True, ["are integers", "are even integers"]),
    ("Suppose that $x$ is a prime.", True, ["are integers", "are primes"]),
    ("For every integer $x>7$ we have $x^2>49$.", True, ["are integers"]),
]
# (the words about both letters, the words about the known one alone, what introduces the new one)
CONDITIONS = [
    ("are integers", "is an integer", "integer $y$"),
    ("are even integers", "is an even integer", "even integer $y$"),
    ("are positive integers", "is a positive integer", "positive integer $y$"),
    ("are primes", "is a prime", "prime $y$"),
    ("are negative", "is negative", "real number $y<0$"),
    ("are real numbers", None, "real number $y$"),
]
STATEMENTS = ["$f(x)>f(y)$", "$x+y\\in A$", "$f(x+y)$ is positive"]

ASSUMED = [
    "$f(x)>0$ for all $x>0$",
    "$f(x)\\ge0$ for every $x\\ge2$",
    "for all $x>0$ we have $f(x)>0$",
    "$f(x)>0$ whenever $x>0$",
    "$f(x)>0$ for $x>0$",
    "$f(x)>0$ if and only if $x>0$",
    "$f(x)=0$ only if $x=0$",
    "$f(x)=0$ for some $x>0$",
    "$f(x)>0$ for all $x$",
    "$f$ is bounded and $f(x)>0$ for all $x>0$",
    "there is $c>0$ such that $f(x)>c$ for all $x>0$",
    "there is $x>0$ with $f(x)=0$",
    "$f(x)>1$ for all $x\\in A$",
]
ASSUMING = ["Let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be a function. Suppose that ", "Let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be a function such that "]
BEHIND = [
    "Let $x$ be an integer.",
    "Let $x$ be a positive integer.",
    "Let $x$ be a prime number.",
    "Let $x$ be a real number.",
    "Let $x>1$.",
    "Let $x\\in A$.",
    "Let $x$ be a real number with $x^2>1$.",
]
CLAIMED = [
    "If $x$ is an integer with $x>1$, then $x^2>1$.",
    "If $x>1$, then $x^2>1$.",
    "If $x^2>1$, then $x\\ne0$.",
    "For every prime number $x$ we have $x>1$.",
]
CLAIMS = ["Then $f(1)>0$.", "Then $f(b)\\ge0$.", "Then $f(x+1)>0$."]


def other(s):
    """The statement with another letter for `x`."""
    return re.sub(r"\bx\b", "z", s)


def claims(place, link):
    """Whether two statements with this word between them stand in this place: a consequence is a claim, and no part of a condition."""
    return not (place.startswith("If") and ("hence" in link or "so" in link))


def ranges():
    """(the theorem, its plain form: none if its words leave it open)"""
    for place, first, said, r in itertools.product(PLACES, OTHERS, SAID, RANGES):
        second = said + " " + r
        for link in OPEN + PARTED:
            if not claims(place, link):
                continue
            # (with another letter, `so` is read in a claim, and a condition has to say `so that`)
            word = ", so that " if link == ", so " and place.startswith("Suppose") else link
            plain = SAY + RESULT + place.format(first + word + other(second))
            yield SAY + RESULT + place.format(first + link + second), plain if link in PARTED else None
            yield SAY + RESULT + place.format(second + link + first), None
            if place == PLACES[0]:
                front = "For every real number $x$, " + first + link
                yield SAY + front + second + ".", SAY + front + other(second) + "." if link in PARTED else None


def subjects():
    """The same for a subject, or `there is`, that introduces the letter."""
    for place, first, (s, more) in itertools.product(PLACES, OTHERS, SUBJECTS + OBJECTS):
        exists = s.startswith("there is")
        for link in OPEN + PARTED:
            if not claims(place, link):
                continue
            yield SAY + RESULT + place.format(first + link + s), SAY + RESULT + place.format(first + link + other(s))
            goes_on = link in (" and ", " or ") or exists and more == "always" and link in (" but ", " implies ")
            goes_on = goes_on and (more == "always" or more == "formula" and first.endswith("$"))
            yield SAY + RESULT + place.format(s + link + first), SAY + RESULT + place.format(other(s + link + first)) if goes_on else None
    for place, (s, _) in itertools.product(PLACES, SUBJECTS + OBJECTS):
        yield SAY + RESULT + place.format(s), SAY + RESULT + place.format(other(s))


def conditions():
    """The conditions about a known letter and a new one."""
    for (front, apart, known), (both, one, new), s in itertools.product(FRONTS, CONDITIONS, STATEMENTS):
        head = front + " " if apart else front + ", "
        one = None if both in known else one
        cond = f"$x$ and $y$ {both}"
        plain = f"{'For' if apart else 'for'} every {new}, " + (f"if $x$ {one}, then {s}" if one else s) + "."
        have = head if apart else front + " we have "
        for text in (
            head + f"{'If' if apart else 'if'} {cond}, then {s}.",
            have + f"{'Then ' if apart else ''}{s} if {cond}.",
            have + f"{'Then ' if apart else ''}{s} whenever {cond}.",
        ):
            yield SAY + text, SAY + head + plain
        if front.startswith("For every") and not apart:
            yield SAY + front.replace("For every", "Every") + f" satisfies {s} if {cond}.", SAY + head + plain


def assumptions():
    """An assumption that binds a letter, and another sentence that introduces it. (Behind `For every prime number $x$ we have …`, `$f(x)>0$ whenever $x>0$` is about
    this `x`: docs/writing.md, "Read, perhaps with another meaning".)"""
    front = "Let $A$ be a set of real numbers. Let $b$ be a real number. "
    for words, a, claim in itertools.product(ASSUMING, ASSUMED, CLAIMS):
        for s in BEHIND + CLAIMED:
            if "x" in claim and s in CLAIMED:
                continue
            yield front + words + a + f". {s} {claim}", front + words + other(a) + f". {s} {claim}"
            old = s.startswith("For every") and not any(w in a for w in ("all", "every", "there is"))
            if s in CLAIMED and not old and "A" not in a:
                yield front + s + " " + words + a + f". {claim}", front + s + " " + words + other(a) + f". {claim}"


def same(a, b):
    """Whether two reports say the same. A hypothesis that names no letter of the claim is in a reading or not, depending on the letters it binds, and so is a letter
    that nothing in the claim names."""
    return pairs.same(a, b) or pairs.same(*[dict(r, claims=[needed(c) for c in r["claims"]]) for r in (a, b)])


def test(read, part=slice(None)):
    cases = [*ranges(), *subjects(), *conditions(), *assumptions()][part]
    texts = sorted({t for c in cases for t in c if t})
    res = dict(zip(texts, read(texts)))
    for text, plain in cases:
        r = res[text]
        if not r["read"]:
            yield "unread", text, []
        elif plain is None:
            yield "guess", text, r["claims"]
        elif not res[plain]["read"]:
            yield "alone", text, [r["claims"], "the plain form is not read:", plain]
        else:
            p = res[plain]
            yield "right" if same(r, p) else "wrong", text, [*r["claims"], "the plain form:", *p["claims"]]
