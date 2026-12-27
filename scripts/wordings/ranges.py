"""What a letter ranges over that the text gives without a domain: the values at which its terms exist.

In a theorem about a function on `[0,9]` or a list `x_1,…,x_n` (`OBJECTS`), `for all $x$`, `for all $x\\le y$`, `whenever $f(x)=f(y)$`, `there is a unique
$x$ with $f(x)=0$` are about the elements of the domain, and `$i<j$` about the numbers from `1` to `n`, wherever the term stands: in the claim, in a
condition, in a bound of another letter or in the phrase of a counted object. Each wording (`ONE`, `TWO`, …) is compared with the meaning that this
script writes down, as a claim, as a hypothesis and as a condition; the first wording of each list has the range in its words. Of a function on `ℝ` a
letter ranges over all real numbers. A letter that only a hypothesis names (`LEAST`: `Suppose that $f(y)\\ge f(x)$ for all $y$.`) lies in the domain too.
The same holds for letters with a subscript (`renamed`: `$f(x_1)<f(x_2)$ for all $x_1<x_2$`).

A phrase binds its letter for itself alone. Sentences that name the letter elsewhere (`INSIDE`: `If there is an integer $k>m$, then $k>0$.`, `AFTER`:
`Suppose that there is an integer $k>m$. Suppose that $k>0$.`) or that introduce it twice (`AGAIN`: `For every integer $k>3$ there is an integer $k>5$.`)
have to be refused."""

import itertools
import re

from . import readings

R = "\\mathbb{R}"
# (the introduction, its reading, the letters, the term in the text and in the reading, the range of a letter in a phrase and in the reading)
OBJECTS = [
    ("Let $f\\colon[0,9]\\to\\mathbb{R}$ be a function.", "\\forall f\\in F,\\ ", "xy", "f(%s)", "f(%s)", "%s\\in[0,9]", "0\\le %s\\land %s\\le 9"),
    (
        "Let $a<b$ be real numbers and let $f\\colon[a,b]\\to\\mathbb{R}$ be a function.",
        "\\forall a\\in R,\\ \\forall b\\in R\\text{ with }a<b,\\ \\forall f\\in F,\\ ",
        "xy",
        "f(%s)",
        "f(%s)",
        "%s\\in[a,b]",
        "a\\le %s\\land %s\\le b",
    ),
    (
        "Let $A$ be a set of real numbers and let $f\\colon A\\to\\mathbb{R}$ be a function.",
        "\\forall A\\in \\mathbb{R}\\to \\mathrm{Prop},\\ \\forall f\\in F,\\ ",
        "xy",
        "f(%s)",
        "f(%s)",
        "%s\\in A",
        "A(%s)",
    ),
    ("Let $f\\colon(0,\\infty)\\to\\mathbb{R}$ be a function.", "\\forall f\\in F,\\ ", "xy", "f(%s)", "f(%s)", "%s\\in(0,\\infty)", "0<%s"),
    ("Let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be a function.", "\\forall f\\in F,\\ ", "xy", "f(%s)", "f(%s)", "%s\\in\\mathbb{R}", "\\top"),
    ("Let $f\\colon\\mathbb{Z}\\to\\mathbb{R}$ be a function.", "\\forall f\\in F,\\ ", "mn", "f(%s)", "f(%s)", "%s\\in\\mathbb{Z}", "%s\\in \\mathbb{Z}"),
    (
        "Let $x_1,\\dots,x_n$ be real numbers.",
        "\\forall n\\in \\mathbb{Z}\\text{ with }1\\le n,\\ \\forall x\\in F,\\ ",
        "ij",
        "x_%s",
        "x(%s)",
        "1\\le %s\\le n",
        "%s\\in \\mathbb{Z}\\land 1\\le %s\\land %s\\le n",
    ),
    (
        "Let $(x_n)$ be a sequence of real numbers.",
        "\\forall x\\in \\mathbb{R}\\to \\mathbb{R}\\text{ with }(\\forall y\\in R\\text{ with }\\neg (y\\in \\mathbb{Z}\\land 0\\le y),\\ x(y)=0),\\ ",
        "ij",
        "x_%s",
        "x(%s)",
        "%s\\in\\mathbb{N}",
        "%s\\in \\mathbb{Z}\\land 0\\le %s",
    ),
]
# One letter: all with the condition {P} have the property {Q}. {D}: the letter with its range.
ONE = [
    "for all ${D}$ with ${P}$, we have ${Q}$",
    "if ${P}$, then ${Q}$",
    "for all ${x}$ with ${P}$, we have ${Q}$",
    "for every ${x}$ with ${P}$, we have ${Q}$",
    "for all ${x}$, if ${P}$, then ${Q}$",
    "for all ${x}$, ${P}$ implies ${Q}$",
    "for all ${x}$, we have ${Q}$ whenever ${P}$",
    "${Q}$ for all ${x}$ with ${P}$",
    "${Q}$ for every ${x}$ with ${P}$",
    "${Q}$ for all ${x}$ such that ${P}$",
    "${Q}$ whenever ${P}$",
    "${Q}$ if ${P}$",
    "${Q}$ provided that ${P}$",
    "whenever ${P}$, we have ${Q}$",
    "${P}$ implies ${Q}$",
    "${P}$ implies that ${Q}$",
    "${P}$ only if ${Q}$",
]
# (a bound alone)
BOUND = ["for all ${P}$, we have ${Q}$", "for every ${P}$, we have ${Q}$", "${Q}$ for all ${P}$", "${Q}$ for every ${P}$", "for ${P}$, we have ${Q}$"]
# (the letter of a sentence of its own)
OWN = ["Suppose that ${P}$. Then ${Q}$.", "Let ${x}$ be such that ${P}$. Then ${Q}$."]
# (a bound {B} and a condition)
BOTH = [
    "for all ${D}$ with ${B}$ and ${P}$, we have ${Q}$",
    "if ${B}$ and ${P}$, then ${Q}$",
    "for all ${B}$ with ${P}$, we have ${Q}$",
    "for all ${B}$, if ${P}$, then ${Q}$",
    "${Q}$ for all ${B}$ with ${P}$",
    "${Q}$ whenever ${B}$ and ${P}$",
]
OWN_BOTH = ["Suppose that ${B}$ and ${P}$. Then ${Q}$.", "Suppose that ${P}$ and ${B}$. Then ${Q}$.", "Let ${B}$ be such that ${P}$. Then ${Q}$."]
# The value at the letter is the least one.
LEAST = [
    "for all ${D}$, if ${P}$ for all ${E}$, then ${Q}$",
    "if ${P}$ for all ${y}$, then ${Q}$",
    "if ${P}$ for every ${E}$, then ${Q}$",
    "for all ${x}$, if ${P}$ for all ${y}$, then ${Q}$",
    "for all ${x}$ such that ${P}$ for all ${y}$, we have ${Q}$",
]
OWN_LEAST = ["Suppose that ${P}$ for all ${y}$. Then ${Q}$.", "Suppose that ${P}$ for every ${E}$. Then ${Q}$.", "Let ${x}$ be such that ${P}$ for all ${y}$. Then ${Q}$."]
# Two letters.
TWO = [
    "for all ${D}$ and all ${E}$ with ${P}$, we have ${Q}$",
    "if ${P}$, then ${Q}$",
    "for all ${x}$ and ${y}$ with ${P}$, we have ${Q}$",
    "for all ${x},{y}$ with ${P}$, we have ${Q}$",
    "for all ${x}$ and ${y}$, if ${P}$, then ${Q}$",
    "for all ${x}$, if ${P}$, then ${Q}$",
    "for all ${x}$, we have ${Q}$ whenever ${P}$",
    "for all ${x}$ and all ${y}$ with ${P}$, we have ${Q}$",
    "${Q}$ for all ${x}$ and ${y}$ with ${P}$",
    "${Q}$ for all ${x},{y}$ with ${P}$",
    "${Q}$ whenever ${P}$",
    "${Q}$ if ${P}$",
    "whenever ${P}$, we have ${Q}$",
    "${P}$ implies ${Q}$",
    "${P}$ only if ${Q}$",
]
BOUNDS = [
    "for all ${P}$, we have ${Q}$",
    "${Q}$ for all ${P}$",
    "for all ${y}$ and all ${P}$, we have ${Q}$",
    "for all ${x}$ and all ${y}>{x}$, we have ${Q}$",
    "${Q}$ for all ${y}$ and all ${P}$",
]
# Three letters.
THREE = ["if ${P}$, then ${Q}$", "for all ${P}$, we have ${Q}$", "${Q}$ for all ${P}$", "${Q}$ whenever ${P}$"]
# A bound of another letter `r` has the term {t}.
OTHER = [
    "for all ${D}$ and all real numbers $r>{t}$, we have $r>7$",
    "for all ${x}$ and all $r>{t}$, we have $r>7$",
    "for all ${x}$ and all real numbers $r>{t}$, we have $r>7$",
    "for all ${x}$ and all real numbers $r$ with $r>{t}$, we have $r>7$",
    "$r>7$ for all ${x}$ and all $r>{t}$",
    "for all ${x}$, we have $r>7$ for all $r>{t}$",
    "for all ${x}$, every real number $r>{t}$ satisfies $r>7$",
]
# There is a letter with {P}.
SOME = [
    "there is ${D}$ with ${P}$",
    "there is ${x}$ with ${P}$",
    "there is ${x}$ such that ${P}$",
    "there exists ${x}$ such that ${P}$",
    "there is an ${x}$ with ${P}$",
    "there exists an ${x}$ such that ${P}$",
    "${P}$ for some ${x}$",
    "for some ${x}$, we have ${P}$",
]
NONE = ["there is no ${D}$ with ${P}$", "there is no ${x}$ with ${P}$", "there is no ${x}$ such that ${P}$", "there does not exist ${x}$ such that ${P}$"]
ONLY = [
    "there is a unique ${D}$ with ${P}$",
    "there is a unique ${x}$ with ${P}$",
    "there is a unique ${x}$ such that ${P}$",
    "there is exactly one ${x}$ with ${P}$",
    "there exists a unique ${x}$ such that ${P}$",
]
PAIR = [
    "there are ${D}$ and ${E}$ with ${B}$ and ${P}$",
    "there are ${B}$ with ${P}$",
    "there are ${B}$ such that ${P}$",
    "${P}$ for some ${B}$",
    "there are ${x}$ and ${y}$ with ${B}$ and ${P}$",
    "for some ${B}$, we have ${P}$",
]
NO_PAIR = ["there are no ${D}$ and ${E}$ with ${B}$ and ${P}$", "there is no ${B}$ with ${P}$", "there are no ${B}$ with ${P}$", "there are no ${B}$ such that ${P}$"]
# Counted objects: with the range in the words, and with a bound alone.
COUNTED = ["there are at least two ${}$ with ${P}$", "there are at most two ${}$ with ${P}$", "there are exactly two ${}$ with ${P}$", "there are infinitely many ${}$ such that ${P}$"]
# Integers `k` between the term and `7`, for every value of the letter.
WITHIN = ["there is an integer {}", "there is no integer {}", "there is a unique integer {}", "there is exactly one integer {}", "there are at least two integers {}"]
WITHIN += ["there is at most one integer {}", "there are infinitely many integers {}"]
SAID = ["$k$ with $k>{t}$ and $k<7$", "$k>{t}$ with $k<7$", "$k>{t}$ such that $k<7$", "$k$ such that $k>{t}$ and $k<7$"]

# A phrase that binds `k`, and statements about `k` around it.
PHRASES = [
    "there is an integer $k>m$",
    "there is an integer $k$ with $k>m$",
    "there exists an integer $k>m$ such that $k>2$",
    "there is a unique integer $k>m$",
    "there is exactly one integer $k$ with $k>m$",
    "there are infinitely many integers $k>m$",
    "there are infinitely many integers $k$ with $k>m$",
    "there are at least two integers $k>m$",
    "there are exactly two integers $k$ with $k>m$",
    "there are at most two integers $k$ such that $k>m$",
    "$m$ has a prime divisor $k$",
    "$m$ has a prime divisor $k>5$",
    "$m$ has exactly two divisors $k$",
    "every integer $k>m$ is positive",
    "every integer $k>m$ satisfies $k>3$",
    "some integer $k>m$ is positive",
    "no integer $k>m$ is negative",
]
ABOUT = ["$k>0$", "$k$ is positive", "$k+m>0$"]
INSIDE = ["If {p}, then {s}.", "Then {s} if {p}.", "Then {s} whenever {p}.", "Suppose that {p}. Then {s}.", "Then {p} only if {s}.", "Then {p} if and only if {s}."]
# (of an object that there is)
AFTER = ["Suppose that {p}. Suppose that {s}. Then $m>2$.", "Suppose that {p}. If {s}, then $m>2$."]
AGAIN = [
    "For every integer $k>3$, {p}.",
    "Then {p} for every integer $k>3$.",
    "There is an integer $k>3$ such that {p}.",
    "Suppose that for all integers $k>3$, {p}. Then $m>0$.",
    "For all integers $k$ and $l$, {p}.",
]


def reading(s):
    return s.replace("\\in F,", "\\in \\mathbb{R}\\to \\mathbb{R},").replace("\\in R", "\\in \\mathbb{R}")


def capital(s):
    return s[0].upper() + s[1:] if s[0] != "$" else "Then " + s


def places(intro, front, wording, meaning, claim):
    """(the theorem, its readings) for a statement as a claim, as a hypothesis and as a condition of the `claim`."""
    yield f"{intro} {capital(wording)}.", [front + m for m in meaning]
    said, read = claim
    under = [front + "(" + m + ")\\Rightarrow " + read for m in meaning]
    yield f"{intro} Suppose that {wording}. Then ${said}$.", under
    # (a condition with another one in it: `If $f(x)<f(y)$ whenever $x<y$, then …`)
    words = set(wording.split())
    if "if" not in words and not wording.startswith("whenever"):
        yield f"{intro} If {wording}, then ${said}$.", under
    if not words & {"if", "whenever", "implies", "provided"}:
        yield f"{intro} Then ${said}$ if {wording}.", under


def slim(cs):
    """The conditions, without the end of `[0,9]` that `$x<5$` implies."""
    return frozenset(c for c in cs if not (c[0] == "a" and c[1].endswith("\\le 9") and ("a", c[1].replace("\\le 9", "<5")) in cs))


def deep(t):
    """A tree with its conditions at the last letter, inside as well: `∀x (C ⇒ ∀y (D ⇒ A))` as `∀x ∀y (C ∧ D ⇒ A)`, `∃x (C ∧ ∃y D)` as `∃x ∃y (C ∧ D)`."""
    if t[0] in ("all", "ex", "ae"):
        return (t[0], t[1], deep(t[2]))
    if t[0] == "imp":
        if t[2][0] == "all":
            return deep(("all", t[2][1], readings.imp(t[1], t[2][2])))
        return ("imp", slim(frozenset(map(deep, t[1]))), deep(t[2]))
    if t[0] == "and":
        inner = [c for c in t[1] if c[0] == "ex"]
        if len(inner) == 1 and all(c[0] == "a" for c in t[1] - {inner[0]}):
            return deep(("ex", inner[0][1], readings.mk([*t[1] - {inner[0]}, inner[0][2]])))
        return readings.mk(slim(frozenset(map(deep, t[1]))))
    if t[0] in ("not", "iff"):
        return (t[0],) + tuple(map(deep, t[1:]))
    return t


def normal(s):
    n, t = readings.plain(s)
    return n, deep(t)


def same(c, d):
    """Whether two readings say the same, up to the order of the letters in front of them."""
    if normal(c) == normal(d):
        return True
    kinds, rest = readings.gathered(d)
    forms = normal(d), normal("".join(kinds) + rest)
    return any(normal(o) in forms for o in readings.orders(c))


def statements(letters, term, read, phrase, range_):
    """(the wordings of one statement, its meaning: of its forms one is the reading)"""
    x, y = letters

    def said(v):
        return range_.replace("%s", v)

    def all_(vs, conditions, claim):
        """The statement with its letters in every order: the conditions stand at the last one."""
        for order in itertools.permutations(vs):
            front = [f"\\forall {v}\\in R" for v in order]
            yield ",\\ ".join(front) + "\\text{ with }" + "\\land ".join([said(v) for v in vs] + conditions) + ",\\ " + claim

    def some(vs, conditions):
        for order in itertools.permutations(vs):
            yield "".join(f"\\exists {v}\\in R,\\ " for v in order) + "\\land ".join([said(v) for v in vs] + conditions)

    def fill(wordings, **parts):
        parts = {"x": x, "y": y, "D": phrase % x, "E": phrase % y, "t": term % x, **parts}
        return [w.format(**parts) for w in wordings]

    fx, fy, gx, gy = term % x, term % y, read % x, read % y
    # the term in the condition, and in the claim
    yield fill(ONE, P=f"{fx}=0", Q=f"{x}>3"), [*all_([x], [f"{gx}=0"], f"3<{x}")], fill(OWN, P=f"{fx}=0", Q=f"{x}>3")
    yield fill(ONE + BOUND, P=f"{x}<5", Q=f"{fx}>0"), [*all_([x], [f"{x}<5"], f"0<{gx}")], []
    parts = {"B": f"{x}<5", "P": f"{fx}=0", "Q": f"{x}>3"}
    yield fill(BOTH, **parts), [*all_([x], [f"{x}<5", f"{gx}=0"], f"3<{x}")], fill(OWN_BOTH, **parts)
    least = [m for v in [f"\\forall {y}\\in R\\text{{ with }}{said(y)},\\ {gx}\\le {gy}"] for m in all_([x], [f"({v})"], f"3<{x}")]
    yield fill(LEAST, P=f"{fy}\\ge {fx}", Q=f"{x}>3"), least, fill(OWN_LEAST, P=f"{fy}\\ge {fx}", Q=f"{x}>3")
    yield fill(TWO + BOUNDS, P=f"{x}<{y}", Q=f"{fx}<{fy}"), [*all_([x, y], [f"{x}<{y}"], f"{gx}<{gy}")], []
    yield fill(TWO, P=f"{fx}={fy}", Q=f"{x}={y}"), [*all_([x, y], [f"{gx}={gy}"], f"{x}={y}")], fill(OWN[:1], P=f"{fx}={fy}", Q=f"{x}={y}")
    z = {"y": "z", "n": "k", "j": "k"}[y]
    yield fill(THREE, P=f"{x}<{y}<{z}", Q=f"{fx}+{fy}<{term % z}"), [*all_([x, y, z], [f"{x}<{y}", f"{y}<{z}"], f"{gx}+{gy}<{read % z}")], []
    yield fill(OTHER), [f"\\forall {x}\\in R\\text{{ with }}{said(x)},\\ \\forall r\\in R\\text{{ with }}{gx}<r,\\ 7<r"], []
    for bound, less in (("", []), ("<5", [f"{x}<5"])):
        letter = {"x": x + bound, "D": phrase % x} if not bound else {"x": x + bound, "D": phrase % x, "P": f"{x}<5$ and ${fx}=0"}
        first = fill([ONLY[0]], **{"P": f"{fx}=0", **letter})
        exists = [*some([x], less + [f"{gx}=0"])]
        yield fill(SOME[:1], **{"P": f"{fx}=0", **letter}) + fill(SOME[1:], P=f"{fx}=0", x=x + bound), exists, []
        yield fill(NONE[:1], **{"P": f"{fx}=0", **letter}) + fill(NONE[1:], P=f"{fx}=0", x=x + bound), ["\\neg (" + m + ")" for m in exists], []
        other = exists[0][len(f"\\exists {x}\\in R,\\ ") :]
        another = readings.letters(other, lambda c: "z" if c == x else c)
        yield first + fill(ONLY[1:], P=f"{fx}=0", x=x + bound), [f"{exists[0]}\\land (\\forall z\\in R\\text{{ with }}{another},\\ z={x})"], []
    pair = [*some([x, y], [f"{x}<{y}", f"{gx}={gy}"])]
    yield fill(PAIR, B=f"{x}<{y}", P=f"{fx}={fy}"), pair, []
    yield fill(NO_PAIR, B=f"{x}<{y}", P=f"{fx}={fy}"), ["\\neg (" + m + ")" for m in pair], []


def compared(letters, term, phrase):
    """(a wording, the one with the range in its words)"""
    x = letters[0]
    t = term % x
    # (`$x<5$` says that `x` is at most `9`)
    below = phrase.replace("[0,9]", "[0,5)")
    for w in COUNTED:
        yield w.replace("{}", x + "<5").replace("{P}", t + "=0"), w.replace("{}", below % x).replace("{P}", f"{t}=0" if below != phrase else f"{x}<5$ and ${t}=0")
    for w, s in itertools.product(WITHIN, SAID):
        for front in (f"for all ${x}$, ", f"for every ${x}$, "):
            yield front + w.format(s.format(t=t)), f"for all ${phrase % x}$, " + w.format(SAID[0].format(t=t))


def renamed(text):
    """The text with `x_1`, `x_2` and `x_3` in the place of `x`, `y` and `z`."""
    names = {"x": "x_1", "y": "x_2", "z": "x_3"}
    parts = text.split("$")
    return "$".join(re.sub(r"(?<![a-z\\\\])[xyz](?![a-z])", lambda m: names[m[0]], p) if i % 2 else p for i, p in enumerate(parts))


def about(thing):
    """(a theorem about one of the `OBJECTS`, what its reading may be, or the theorem that says the same)"""
    intro, front, letters, term, read, phrase, range_ = thing
    claim = (term % 1 + "=7", read % 1 + "=7")
    for wordings, meaning, own in statements(letters, term, read, phrase, range_):
        for w in wordings:
            yield from places(intro, front, w, meaning, claim)
        for text in own:
            yield f"{intro} {text}", [front + m for m in meaning]
    for wording, plain in compared(letters, term, phrase):
        for (text, _), (other, _) in zip(places(intro, front, wording, [], claim), places(intro, front, plain, [], claim)):
            yield text, other


def refused():
    intro = "Let $m$ be an integer. "
    for p, s, place in itertools.product(PHRASES, ABOUT, INSIDE + AFTER):
        # (`there is an integer $k$ with $k>m$ if and only if $k>0$`: all of it may be said of `k`)
        if place.startswith("Then {p}") and {"with", "that"} & set(p.split()):
            continue
        # (`every integer $k>m$ is positive if and only if $k$ is odd`: both sides are about the object of `every`)
        if place.startswith("Then {p}") and p.startswith("every"):
            continue
        # (`every integer $k>m$ is positive`: a later `k` is another number)
        if place in AFTER and p.split()[0] in ("every", "some", "no"):
            continue
        yield intro + place.format(p=p, s=s)
    for p, place in itertools.product(PHRASES, AGAIN):
        yield intro + place.format(p=p)


def cases():
    """(the theorem, what its reading may be; `None`: it is refused; or the theorem that says the same)"""
    for thing in OBJECTS:
        yield from about(thing)
    for text, other in about(OBJECTS[0]):
        yield renamed(text), other
    for text in refused():
        yield text, None


def test(read, part=slice(None)):
    chosen = [*cases()][part]
    texts = sorted({t for text, meaning in chosen for t in (text, meaning) if isinstance(t, str)})
    res = dict(zip(texts, read(texts)))
    for text, meaning in chosen:
        r = res[text]
        if not r["read"]:
            yield "unread", text, []
        elif meaning is None:
            yield "guess", text, r["claims"]
        elif isinstance(meaning, str):
            p = res[meaning]
            kind = "alone" if not p["read"] else "right" if len(r["claims"]) == 1 and same(r["claims"][0], p["claims"][0]) else "wrong"
            yield kind, text, [*r["claims"], "the plain form:", meaning, *p["claims"]]
        else:
            forms = [reading(m) for m in meaning]
            right = len(r["claims"]) == 1 and any(same(r["claims"][0], m) for m in forms)
            yield "right" if right else "wrong", text, [*r["claims"], "the meaning:", *forms]
