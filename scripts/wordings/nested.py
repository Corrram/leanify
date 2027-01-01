"""A quantifier phrase that names a letter in force: the letter keeps its meaning, and the phrase introduces its own letter alone.

An outer sentence or phrase introduces one letter (`There is an integer $N$ such that …`), and an inner phrase says that its own letter
is greater than this one, divides it, or lies in it (`for all integers $n>N$ …`). Each inner phrase is compared with its plain form,
in which the condition stands apart: `for every integer $n$ with $n>N$, …`, `there is an integer $n$ such that $n>N$ and …`.

The letter in force can also be the object of the statement, and the phrase or two of them stand behind it (`SUBJECTS`): `Every integer $N$ satisfies
$n^2\\ne N+k$ for all integers $n>N$ and all integers $k>n$.`"""

import itertools

from . import pairs

# (what the outer letter is, the letter, with an article); `SAY` are the places in which the inner phrase stands
OUTER = {
    "integer": ("$N$", "an integer"),
    "real number": ("$M$", "a real number"),
    "set of real numbers": ("$A$", "a set of real numbers"),
}
SAY = [
    "Let {a} be {o}. Then {P}.",
    "Let {a} be {o}. {Q}.",
    "There is {o} {a} such that {P}.",
    "For every {n} {a}, {P}.",
    "If {a} is {o}, then {P}.",
    "Suppose that there is {o} {a} such that {P}. Then $2<3$.",
    "Suppose that {P}, where {a} is {o}. Then $2<3$.",
]
# the same place in the plain form, where it is another one
PLACE = {SAY[-1]: "Let {a} be {o}. Suppose that {P}. Then $2<3$."}
# (the outer letter's kind, singular, plural, the inner letter, its relation to the outer letter, the statement about both)
INNER = [
    ("integer", "integer", "integers", "$n$", "$n>N$", "$n^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n\\ge N$", "$n^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n<N$", "$n^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n\\le N$", "$n^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n\\ne N$", "$n^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n>N^2$", "$n^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n\\ge N+1$", "$n^2\\ne 7$"),
    ("integer", "prime", "primes", "$p$", "$p>N$", "$p^2\\ne N+7$"),
    ("integer", "positive integer", "positive integers", "$n$", "$n>N$", "$n^2\\ne N+7$"),
    ("integer", "real number", "real numbers", "$x$", "$x>N$", "$x^2\\ne N+7$"),
    ("integer", "integer", "integers", "$n$", "$n>N$", "$n^2$ is odd"),
    ("real number", "real number", "real numbers", "$x$", "$x>M$", "$x^2\\ne M+7$"),
    ("real number", "real number", "real numbers", "$x$", "$x\\le M$", "$x^2\\ne M+7$"),
    ("real number", "real number", "real numbers", "$x$", "$x\\ne M$", "$x^2\\ne M+7$"),
    ("real number", "integer", "integers", "$n$", "$n\\ge M$", "$n^2\\ne M+7$"),
    ("real number", "positive real number", "positive real numbers", "$x$", "$x>M$", "$x^2\\ne 7$"),
    ("set of real numbers", "real number", "real numbers", "$x$", "$x\\in A$", "$x^2\\ne 7$"),
    ("set of real numbers", "integer", "integers", "$n$", "$n\\in A$", "$n^2\\ne 7$"),
    ("set of real numbers", "set", "sets", "$B$", "$B\\subseteq A$", "$1\\notin B$"),
]
# the inner phrases for every object and for some object; `{g}` is the relation as a formula, `{an}` the article, `{s}` and `{p}` the noun
EVERY = [
    "for every {s} {g}, {S}",
    "for every {s} {g} we have {S}",
    "for each {s} {g}, {S}",
    "for any {s} {g}, {S}",
    "for all {p} {g}, {S}",
    "for all {p} {g} we have {S}",
    "for all {p} {x} with {g}, {S}",
    "for all {p} {x} with {g} we have {S}",
    "for every {s} {x} such that {g}, {S}",
    "whenever {g} is {an} {s}, {S}",
    "whenever {x} is {an} {s} with {g}, {S}",
    "if {g} is {an} {s}, then {S}",
    "if {x} is {an} {s} with {g}, then {S}",
    "{S} for every {s} {g}",
    "{S} for all {p} {g}",
    "{S} for all {p} {x} with {g}",
    "{S} whenever {x} is {an} {s} with {g}",
    "{S} for every {s} {x} with {g}",
]
SOME = [
    "there is {an} {s} {g} such that {S}",
    "there is {an} {s} {g} with {S}",
    "there exists {an} {s} {g} such that {S}",
    "there are {p} {g} such that {S}",
    "there is {an} {s} {x} with {g} such that {S}",
    "there is {an} {s} {x} with {g} and {S}",
    "for some {s} {g} we have {S}",
    "{S} for some {s} {g}",
    "{S} for some {s} {x} with {g}",
]
PLAIN = {
    "every": "for every {s} {x} with {g}, {S}",
    "some": "there is {an} {s} {x} such that {g} and {S}",
}
# the statement about its own object: the subject, the places of the statement, and the phrases behind it
SUBJECTS = ["every {n} {a} satisfies {S}", "each {n} {a} satisfies {S}", "all {m} {a} satisfy {S}"]
AROUND = [
    ("{P}.", "{P}."),
    ("If {P}, then $2<3$.", "If {P}, then $2<3$."),
    ("Suppose that {P}. Then $2<3$.", "Suppose that {P}. Then $2<3$."),
    ("Then $2<3$ if and only if {P}.", "Then $2<3$ if and only if {P}."),
    ("Then {P}, and $2<3$.", "Then {P}. Moreover, $2<3$."),
]
BEHIND = [
    ("for every {s} {g}", "for every {s} {x} with {g}, {S}"),
    ("for all {p} {g}", "for every {s} {x} with {g}, {S}"),
    ("for all {p} {x} with {g}", "for every {s} {x} with {g}, {S}"),
    ("for some {s} {g}", "there is {an} {s} {x} such that {g} and {S}"),
]
# a second phrase, about an integer greater than the first letter
SECOND = [
    ("and all integers {k}", "for every integer {k'} with {k}, {S}"),
    ("and every integer {k}", "for every integer {k'} with {k}, {S}"),
    ("and all integers {k'} with {k}", "for every integer {k'} with {k}, {S}"),
]


def cap(s):
    return s[:1].upper() + s[1:]


def fill(form, names):
    for k, v in names.items():
        form = form.replace("{" + k + "}", v)
    return form


def sentences():
    """(the theorem, its plain form)"""
    for (o, s, p, x, g, S), say in itertools.product(INNER, SAY):
        a, an_o = OUTER[o]
        an = "an" if s[0] in "aeio" else "a"
        inner = {"s": s, "p": p, "x": x, "g": g, "S": S, "an": an}
        for kind, forms in (("every", EVERY), ("some", SOME)):
            plain = fill(PLAIN[kind], inner)
            for form in forms:
                text = fill(form, inner)
                if text != plain and not (text.startswith("$") and "{Q}" in say):
                    yield tuple(fill(place, {"a": a, "o": an_o, "n": o, "P": t, "Q": cap(t)}) for place, t in ((say, text), (PLACE.get(say, say), plain)))


def objects():
    """(the theorem, its plain form) for the statements about their own object"""
    for (o, s, p, x, g, S), subject, places in itertools.product(INNER, SUBJECTS, AROUND):
        if not S.endswith("$"):
            continue
        a = OUTER[o][0]
        plural = "sets of real numbers" if o.startswith("set") else o + "s"
        for two in (None, *SECOND):
            # (`k` is compared with the first letter, which is a number)
            if two and x == "$B$":
                continue
            k = "$k>" + x[1:]
            said = S[:-1] + ("+k$" if two else "$")
            names = {"s": s, "p": p, "x": x, "g": g, "S": said, "an": "an" if s[0] in "aeio" else "a", "n": o, "m": plural, "a": a, "k": k, "k'": "$k$"}
            for behind, plain in BEHIND:
                if two and "some" in behind:
                    continue
                text = fill(subject + " " + behind + (" " + two[0] if two else ""), names)
                if two:
                    plain = plain.replace("{S}", two[1])
                plain = "for every {n} {a}, " + plain
                yield tuple(cap(place.replace("{P}", t)) for place, t in zip(places, (text, fill(plain, names))))


def test(read, part=slice(None)):
    cases = [*sentences(), *objects()][part]
    texts = sorted({t for c in cases for t in c})
    res = dict(zip(texts, read(texts)))
    for text, plain in cases:
        r, p = res[text], res[plain]
        if not r["read"]:
            yield "unread", text, []
        elif not p["read"]:
            yield "alone", text, [r["claims"], "the plain form is not read:", plain]
        else:
            yield "right" if pairs.same(r, p) else "wrong", text, [*r["claims"], "the plain form:", *p["claims"]]
