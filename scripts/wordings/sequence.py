"""Two statements in one theorem: the second one says what it says alone.

A statement that says what its letters are (`If $n$ is an even integer, …`, `For every $x\\in[0,1]$ …`) has the same reading after a
statement that uses the same letters. So has a condition after another condition on the letter (`If $x>0$, …. If $x<0$, …`). A `Let` holds
to the end of the theorem, and the range at the front of a statement holds for the conditions after it: there a condition on the letter
(`Let $n$ be a prime. …. If $n$ is odd, …`) has the reading that it has after the `Let` alone. What a letter is (an integer) holds for the
conditions after it, also in the plural (`If $a$ and $b$ are integers, …. If $a$ and $b$ are odd, …`). In a chain after a plural noun
(`for all integers $m<n$`) a letter after the first one keeps the meaning that a `Let` gave it. Where the words do not say which conditions
hold, or where the conditions exclude each other, Leanify refuses the second statement (`unread`)."""

import itertools
import re

from . import pairs
from .readings import needed

# statements about any number: a quantifier phrase introduces the letter anew, also after a `Let`; those that begin with a range, each with
# this range as an assumption
RANGES = {
    "For every integer $n$ we have $n^2\\ge n$.": "Let $n$ be an integer. ",
    "For every integer $n>2$, $n^2>4$.": "Let $n>2$ be an integer. ",
    "For all integers $m$ and $n$ with $m<n$ we have $m^3<n^3$.": "Let $m$ and $n$ be integers with $m<n$. ",
    "For every $n\\in\\mathbb{Z}$, $n^2+n$ is even.": "Let $n\\in\\mathbb{Z}$. ",
    "For all integers $m<n$ we have $m^3<n^3$.": "Let $m<n$ be integers. ",
    "For every real number $x$ we have $x^2\\ge0$.": "Let $x$ be a real number. ",
    "For all real numbers $x$ and $y$ with $x<y$ we have $x^3<y^3$.": "Let $x$ and $y$ be real numbers with $x<y$. ",
    "For every real number $x$ there is a real number $y$ with $y>x$.": "Let $x$ be a real number. ",
    "For every $x\\in[0,1]$ we have $x^2\\le x$.": "Let $x\\in[0,1]$. ",
    "For every finite set $A$ of real numbers there is a real number $x$ with $x\\notin A$.": "Let $A$ be a finite set of real numbers. ",
}
EVERY = [
    *RANGES,
    "Every prime $n$ satisfies $n>1$.",
    "The square of every odd integer $n$ is odd.",
    "There is an integer $n$ with $n^2=4$.",
    "There are integers $m$ and $n$ with $m^2+n^2=5$.",
    "There are integers $m<n$ with $m^2+n^2=5$.",
    "There is an integer $N$ such that for all integers $n>N$ we have $n^2>7$.",
    "$x^3<y^3$ for all real numbers $x<y$.",
    "$n^2+n$ is even for every integer $n$.",
    "There is no integer $n$ with $n^2=2$.",
    "$x^2\\ge0$ for every real number $x$.",
    "There is a real number $x$ with $x^3=2$.",
    "Every finite set $A$ of real numbers is bounded.",
]
# statements with a condition that says what the letter is
SAID = [
    "If $n$ is an even integer, then $n^2$ is even.",
    "If $n$ is an odd integer, then $n^2$ is odd.",
    "If $n>3$ is an integer, then $n^2>9$.",
    "If $n$ is an integer and $n>3$, then $n^2>9$.",
    "If $n>3$ and $n$ is an integer, then $n^2>9$.",
    "If $m$ and $n$ are integers and $n>3$, then $n^2>9$.",
    "If $n>3$ and $m$ and $n$ are integers, then $n^2>9$.",
    "If $n$ is an integer with $n>5$, then $n^2>25$.",
    "If $m$ and $n$ are positive integers, then $mn>0$.",
    "$n^2$ is odd if $n$ is an odd integer.",
    "If $x$ is a real number with $x>1$, then $x^2>x$.",
    "If $x$ is a negative real number, then $x^3<0$.",
    "If $x\\in\\mathbb{R}$, then $x^2\\ge0$.",
    "If $x>0$ and $y>0$ are real numbers, then $x+y>0$.",
    "If $A$ is a finite set of real numbers, then $A$ is bounded.",
    "If $A$ is a finite set of real numbers and $x\\in A$, then $A$ is not empty.",
]
# an assumption that holds to the end of the theorem, and a statement
LET = [
    ("Let $n$ be a prime. ", "Then $n\\ge2$."),
    ("Let $n$ be an integer with $n<0$. ", "Then $n^3<0$."),
    ("Let $m$ and $n$ be positive integers. ", "Then $mn>0$."),
    ("Let $x$ be a negative real number. ", "Then $x^3<0$."),
    ("Let $x$ and $y$ be positive real numbers. ", "Then $x+y>0$."),
    ("Let $x\\in[2,3]$. ", "Then $x^2\\ge4$."),
    ("Suppose that $x$ is a real number with $x<1$. ", "Then $x<2$."),
    ("Let $a<b$ be real numbers. ", "Then $a^3<b^3$."),
    ("Let $A$ be a finite set of real numbers. ", "Then $A$ is bounded."),
    ("Let $A$ be a set of positive real numbers. ", "Then $x>0$ for every $x\\in A$."),
    ("Let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be continuous. ", "Then $f^2$ is continuous."),
    ("Let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be increasing. ", "Then $f(x)\\le f(y)$ for all real numbers $x<y$."),
    ("Let $(a_n)$ be a sequence of real numbers that converges to $0$. ", "Then $(a_n)$ is bounded."),
]
# conditions on one letter and statements about it, for each kind of number
CONDITIONS = {
    "x": [
        "$x>0$",
        "$x<0$",
        "$x\\ge1$",
        "$0<x<1$",
        "$x\\ne0$",
        "$x\\in[0,1]$",
        "$x\\in[2,3]$",
        "$x$ is positive",
        "$x$ is negative",
        "$x>1$ or $x<-1$",
        "$x^2>4$",
    ],
    "n": ["$n>3$", "$n<0$", "$n\\ge5$", "$n$ is even", "$n$ is odd", "$n$ is prime", "$3$ divides $n$", "$n\\ne0$"],
}
STATEMENTS = {"x": ["$x^2<50$", "$x$ is nonzero"], "n": ["$n^2<50$", "$n^2$ is even"]}
FORMS = ["If {C}, then {A}.", "{A} if {C}.", "Whenever {C}, we have {A}.", "{A} whenever {C}."]
KINDS = {
    "x": ["Let $x$ be a real number. ", "Let $x>0$. ", "Let $x$ and $y$ be real numbers with $x<y$. ", "Suppose that $x>-7$. "],
    "n": ["Let $n$ be an integer. ", "Let $n$ be a positive integer. ", "Let $m$ and $n$ be integers with $m<n$. "],
}


# phrases in the plural: a letter after the first one keeps the meaning that a `Let` has given it
CHAINS = [
    "For all integers $m<n$ we have $m^3<n^3$.",
    "There are integers $m<n$ with $m^2+n^2=5$.",
    "$x^3<y^3$ for all real numbers $x<y$.",
]


# two letters: what they are, in an assumption and in the condition of a statement
KINDS_OF_TWO = {
    "Let $a$ and $b$ be integers. ": [
        "If $a$ and $b$ are integers, then $a+b$ is an integer.",
        "If $a$ and $b$ are positive integers, then $a+b>0$.",
        "If $a$ and $b$ are odd integers, then $a+b$ is even.",
        "If $a$ is an integer and $b$ is an integer, then $a+b$ is an integer.",
    ],
    "Let $a$ and $b$ be real numbers. ": [
        "If $a$ and $b$ are real numbers, then $a+b=b+a$.",
        "If $a$ and $b$ are negative real numbers, then $a+b<0$.",
        "If $a,b\\in\\mathbb{R}$, then $a+b=b+a$.",
    ],
}
CONDITIONS_ON_TWO = [
    "$a$ and $b$ are negative",
    "$a$ and $b$ are positive",
    "$a$ and $b$ are both nonzero",
    "$a,b$ are rational",
    "$a$ and $b$ are odd",
    "$a$ is negative and $b$ is negative",
    "$a<0$ and $b<0$",
    "$a>0$ and $b>1$",
    "$a<0$",
    "$a<b$",
]


def letters(text):
    """The letters in the formulas of a text."""
    return set(re.findall(r"[A-Za-z]", re.sub(r"\\[A-Za-z]+", " ", " ".join(re.findall(r"\$([^$]*)\$", text)))))


def cases():
    """(an assumption, the first statement, what holds for the second one, the second statement)"""
    one = [("", s) for s in EVERY + SAID]
    for (let, a), (own, b) in itertools.product(one + LET, one + LET):
        if letters(let + a) & letters(own + b):
            holds = let if b in CHAINS else (let or RANGES.get(a, "")) if b in SAID else ""
            yield let, a, holds if letters(holds) & letters(b) else "", own + b
    for v, conditions in CONDITIONS.items():
        A, B = STATEMENTS[v]
        single = [form.replace("{C}", c) for form in FORMS for c in conditions]
        for let in ([""] if v == "x" else []) + KINDS[v]:
            for a, b in itertools.product(single, single):
                yield let, a.replace("{A}", A), let, b.replace("{A}", B)
        # after a condition on the letter, a statement that says what it is
        for own, s in one + LET:
            if v in letters(own + s):
                for a in single:
                    yield "", a.replace("{A}", A), "", own + s
    for kind, first in KINDS_OF_TWO.items():
        for form in FORMS:
            single = [form.replace("{C}", c).replace("{A}", "$a-b\\ne50$") for c in CONDITIONS_ON_TWO]
            for a, c in itertools.product(first, single):
                yield "", a, kind, c
                yield "", c, "", a
            for c, d in itertools.product(single, single):
                yield kind, c, kind, d


def test(read, part=slice(None)):
    some = list(dict.fromkeys(cases()))[part]
    parts = list(dict.fromkeys(x for let, a, holds, b in some for x in (let + a, holds + b)))
    alone = dict(zip(parts, read(parts)))
    both_read = {c: alone[c[0] + c[1]]["read"] and alone[c[2] + c[3]]["read"] for c in some}
    yield from (("skipped", let + a + " " + b, []) for (let, a, _, b), is_read in both_read.items() if not is_read)
    some = [c for c in some if both_read[c]]
    for (let, a, holds, b), r in zip(some, read([let + a + " " + b for let, a, _, b in some])):
        first, second = alone[let + a], alone[holds + b]
        both = {k: first[k] + second[k] for k in ("claims", "definitions")}
        r["claims"], both["claims"] = [needed(c) for c in r["claims"]], [needed(c) for c in both["claims"]]
        text = let + a + " " + b
        if not r["read"]:
            yield "unread", text, []
        elif pairs.same(r, both):
            yield "right", text, []
        else:
            yield "wrong", text, [*r["claims"], "alone:", *both["claims"]]
