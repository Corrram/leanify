"""Noun phrases as subjects, predicates about numbers, and the places of a statement in a sentence.

Every sentence has the meaning that a reader gives it. The reading of Leanify is evaluated in small models (the integers from -4 to 8,
two finite sets) and compared with it. In the second part the second statement names the letter of the subject
(`Then every divisor $d$ of $a$ is even if and only if $d+a>c$.`); where the letter stands outside its phrase, the sentence has no
meaning and has to be refused."""

import random
import re
from functools import lru_cache
from .formulas import Bad, Parser

D = range(-4, 9)
CTX = "Let $a>1$, $b>2$ and $c>3$ be integers, and let $A$ and $B$ be sets of real numbers with $4\\in A$ and $5\\in B$. "
R = ("$a+b+c\\in A\\cup B$", "((a+b+c) in A or (a+b+c) in B)")
# ---- subjects: (words, number, meaning with P(·) for the predicate)
ALL = lambda c: "all(P(d) for d in D if %s)" % c
ANY = lambda c: "any(P(d) for d in D if %s)" % c
S = [
    ("$a$", 1, "P(a)"),
    ("the number $a$", 1, "P(a)"),
    ("the integer $a$", 1, "P(a)"),
    ("the square of $a$", 1, "P(a*a)"),
    ("the absolute value of $a$", 1, "P(abs(a))"),
    ("$a^2$", 1, "P(a*a)"),
    ("$a+b$", 1, "P(a+b)"),
    ("every divisor of $a$", 1, ALL("div(d,a)")),
    ("each divisor of $a$", 1, ALL("div(d,a)")),
    ("any divisor of $a$", 1, ALL("div(d,a)")),
    ("every divisor $d$ of $a$", 1, ALL("div(d,a)")),
    ("every positive divisor of $a$", 1, ALL("d>0 and div(d,a)")),
    ("every prime divisor of $a$", 1, ALL("prime(d) and div(d,a)")),
    ("every multiple of $a$", 1, ALL("div(a,d)")),
    ("every element of $A$", 1, ALL("d in A")),
    ("every $x\\in A$", 1, ALL("d in A")),
    ("every $x$ in $A$", 1, ALL("d in A")),
    ("every element $x$ of $A$", 1, ALL("d in A")),
    ("every integer greater than $a$", 1, ALL("d>a")),
    ("every integer $n>a$", 1, ALL("d>a")),
    ("every integer that divides $a$", 1, ALL("div(d,a)")),
    ("every integer dividing $a$", 1, ALL("div(d,a)")),
    ("every integer divisible by $a$", 1, ALL("div(a,d)")),
    ("every positive element of $A$", 1, ALL("d>0 and d in A")),
    ("some divisor of $a$", 1, ANY("div(d,a)")),
    ("some element of $A$", 1, ANY("d in A")),
    ("at least one divisor of $a$", 1, ANY("div(d,a)")),
    ("no divisor of $a$", 1, "not " + ANY("div(d,a)")),
    ("no element of $A$", 1, "not " + ANY("d in A")),
    ("no divisor $d$ of $a$", 1, "not " + ANY("div(d,a)")),
    ("no $x\\in A$", 1, "not " + ANY("d in A")),
    ("no $x$ in $A$", 1, "not " + ANY("d in A")),
    ("all divisors of $a$", 2, ALL("div(d,a)")),
    ("all elements of $A$", 2, ALL("d in A")),
    ("all $x\\in A$", 2, ALL("d in A")),
    ("all $x$ in $A$", 2, ALL("d in A")),
    ("all positive divisors of $a$", 2, ALL("d>0 and div(d,a)")),
    ("the divisors of $a$", 2, ALL("div(d,a)")),
    ("the elements of $A$", 2, ALL("d in A")),
    ("$a$ and $c$", 2, "(P(a) and P(c))"),
    ("both $a$ and $c$", 2, "(P(a) and P(c))"),
    ("the numbers $a$ and $c$", 2, "(P(a) and P(c))"),
    ("the square of $a$ and the square of $c$", 2, "(P(a*a) and P(c*c))"),
    ("neither $a$ nor $c$", 1, "not (P(a) or P(c))"),
    ("at least one of $a$ and $c$", 1, "(P(a) or P(c))"),
    ("each of $a$ and $c$", 1, "(P(a) and P(c))"),
    ("$a$ or $c$", 1, "(P(a) or P(c))"),
    ("exactly one of $a$ and $c$", 1, "(bool(P(a))!=bool(P(c)))"),
    ("the sum of $a$ and $c$", 1, "P(a+c)"),
    ("the product of $a$ and $c$", 1, "P(a*c)"),
    ("not every divisor of $a$", 1, "not " + ALL("div(d,a)")),
]
# ---- predicates: (singular, plural, meaning of X)
Pr = [
    ("is even", "are even", "even(X)"),
    ("is not even", "are not even", "not even(X)"),
    ("is positive", "are positive", "X>0"),
    ("is prime", "are prime", "prime(X)"),
    ("divides $b$", "divide $b$", "div(X,b)"),
    ("does not divide $b$", "do not divide $b$", "not div(X,b)"),
    ("divides $b$ and $c$", "divide $b$ and $c$", "div(X,b) and div(X,c)"),
    ("divides $b$ or $c$", "divide $b$ or $c$", "(div(X,b) or div(X,c))"),
    ("divides both $b$ and $c$", "divide both $b$ and $c$", "div(X,b) and div(X,c)"),
    ("divides $b+c$", "divide $b+c$", "div(X,b+c)"),
    ("divides the square of $b$", "divide the square of $b$", "div(X,b*b)"),
    ("is a divisor of $b$", "are divisors of $b$", "div(X,b)"),
    ("is a multiple of $b$", "are multiples of $b$", "div(b,X)"),
    ("is divisible by $b$", "are divisible by $b$", "div(b,X)"),
    ("is not divisible by $b$", "are not divisible by $b$", "not div(b,X)"),
    ("equals $b$", "are equal to $b$", "X==b"),
    ("is equal to $b$", "are equal to $b$", "X==b"),
    ("exceeds $b$", "exceed $b$", "X>b"),
    ("is at most $b$", "are at most $b$", "X<=b"),
    ("is less than $b$", "are less than $b$", "X<b"),
    ("is greater than $b$", "are greater than $b$", "X>b"),
    ("is different from $b$", "are different from $b$", "X!=b"),
    ("belongs to $B$", "belong to $B$", "X in B"),
    ("lies in $B$", "lie in $B$", "X in B"),
    ("is an element of $B$", "are elements of $B$", "X in B"),
    ("is in $B$", "are in $B$", "X in B"),
    ("is even and positive", "are even and positive", "even(X) and X>0"),
    ("is even or positive", "are even or positive", "(even(X) or X>0)"),
    ("is even and divides $b$", "are even and divide $b$", "even(X) and div(X,b)"),
    ("is even or divides $b$", "are even or divide $b$", "(even(X) or div(X,b))"),
    ("is even and at most $b$", "are even and at most $b$", "even(X) and X<=b"),
    ("is less than $b$ and $c$", "are less than $b$ and $c$", "X<b and X<c"),
    ("is less than $b$ or $c$", "are less than $b$ or $c$", "(X<b or X<c)"),
    ("is less than $b$ or even", "are less than $b$ or even", "(X<b or even(X))"),
    ("is at most $b$ or greater than $c$", "are at most $b$ or greater than $c$", "(X<=b or X>c)"),
    ("is a multiple of $b$ or positive", "are multiples of $b$ or positive", "(div(b,X) or X>0)"),
    ("is either equal to $b$ or even", "are either equal to $b$ or even", "(X==b or even(X))"),
    ("is less than $c$ and even", "are less than $c$ and even", "X<c and even(X)"),
    ("is neither even nor positive", "are neither even nor positive", "not (even(X) or X>0)"),
    ("is a perfect square", "are perfect squares", "square(X)"),
    ("is the square of an integer", "are squares of integers", "square(X)"),
    ("has a divisor greater than $b$", "have a divisor greater than $b$", "any(t>b and div(t,X) for t in D)"),
    ("is between $b$ and $c$", "are between $b$ and $c$", None),
    ("is larger than every element of $B$", "are larger than every element of $B$", "all(X>t for t in B)"),
]
imp = lambda p, q: "(not (%s) or (%s))" % (p, q)
iff = lambda p, q: "(bool(%s)==bool(%s))" % (p, q)
r, rm = R
POS = {
    "claim": (lambda s: "Then %s." % s, lambda p: p),
    "suppose": (lambda s: "Suppose that %s. Then %s." % (s, r), lambda p: imp(p, rm)),
    "if": (lambda s: "If %s, then %s." % (s, r), lambda p: imp(p, rm)),
    "iff2": (lambda s: "Then %s if and only if %s." % (r, s), lambda p: iff(p, rm)),
    "iff1": (lambda s: "Then %s if and only if %s." % (s, r), lambda p: iff(p, rm)),
    "and2": (lambda s: "Then %s and %s." % (r, s), lambda p: "(%s) and (%s)" % (rm, p)),
    "and1": (lambda s: "Then %s and %s." % (s, r), lambda p: "(%s) and (%s)" % (rm, p)),
    "or2": (lambda s: "Then %s or %s." % (r, s), lambda p: "(%s) or (%s)" % (rm, p)),
    "or1": (lambda s: "Then %s or %s." % (s, r), lambda p: "(%s) or (%s)" % (rm, p)),
    "ifand": (lambda s: "If $c>7$ and %s, then %s." % (s, r), lambda p: imp("c>7 and (%s)" % p, rm)),
    "andif": (lambda s: "If %s and $c>7$, then %s." % (s, r), lambda p: imp("c>7 and (%s)" % p, rm)),
    "post": (lambda s: "Then %s if %s." % (s, r), lambda p: imp(rm, p)),
    "cond": (lambda s: "Then %s if %s." % (r, s), lambda p: imp(p, rm)),
    "comma": (lambda s: "Then %s, and %s." % (s, r), lambda p: "(%s) and (%s)" % (rm, p)),
    "thenif": (lambda s: "If %s, then %s." % (r, s), lambda p: imp(rm, p)),
    "such": (
        lambda s: "Then there is an integer $t>b$ such that $t<c$ and %s." % s,
        lambda p: "any(t>b and t<c and (%s) for t in D)" % p,
    ),
    "only1": (lambda s: "Then %s only if %s." % (s, r), lambda p: imp(p, rm)),
    "only2": (lambda s: "Then %s only if %s." % (r, s), lambda p: imp(rm, p)),
    "unl1": (lambda s: "Then %s unless %s." % (s, r), lambda p: "(%s) or (%s)" % (rm, p)),
    "unl2": (lambda s: "Then %s unless %s." % (r, s), lambda p: "(%s) or (%s)" % (rm, p)),
    "whenever": (lambda s: "Whenever %s, we have %s." % (s, r), lambda p: imp(p, rm)),
    "iffand": (lambda s: "Then %s if and only if %s and $c>7$." % (r, s), lambda p: iff("c>7 and (%s)" % p, rm)),
}
SO = [
    ("every divisor $d$ of $a$", "div(d,a)", "d"),
    ("every positive divisor $d$ of $a$", "d>0 and div(d,a)", "d"),
    ("every $x\\in A$", "d in A", "x"),
    ("each $x\\in A$", "d in A", "x"),
    ("every element $x$ of $A$", "d in A", "x"),
    ("every integer $n>a$", "d>a", "n"),
    ("every $x\\in A$ with $x<4$", "d in A and d<4", "x"),
    ("every integer $n$", "True", "n"),
    ("every positive integer $n$", "d>0", "n"),
    ("each divisor $d$ of $a$", "div(d,a)", "d"),
]
allo = lambda f: lambda c, p, o: "all(%s for d in D if %s)" % (f(p, o), c)
OWN = {
    "iff": (lambda s, o: "Then %s if and only if %s." % (s, o), allo(iff)),
    "only": (lambda s, o: "Then %s only if %s." % (s, o), allo(imp)),
    "post": (lambda s, o: "Then %s if %s." % (s, o), allo(lambda p, o: imp(o, p))),
    "whenever": (lambda s, o: "Then %s whenever %s." % (s, o), allo(lambda p, o: imp(o, p))),
    "unless": (lambda s, o: "Then %s unless %s." % (s, o), allo(lambda p, o: "(%s) or (%s)" % (p, o))),
    "and": (lambda s, o: "Then %s and %s." % (s, o), allo(lambda p, o: "(%s) and (%s)" % (p, o))),
    "or": (lambda s, o: "Then %s or %s." % (s, o), allo(lambda p, o: "(%s) or (%s)" % (p, o))),
    "comma": (lambda s, o: "Then %s, and %s." % (s, o), allo(lambda p, o: "(%s) and (%s)" % (p, o))),
    "siff": (
        lambda s, o: "Suppose that %s if and only if %s. Then %s." % (s, o, r),
        lambda c, p, o: imp(allo(iff)(c, p, o), rm),
    ),
    "sonly": (
        lambda s, o: "Suppose that %s only if %s. Then %s." % (s, o, r),
        lambda c, p, o: imp(allo(imp)(c, p, o), rm),
    ),
    "spost": (
        lambda s, o: "Suppose that %s if %s. Then %s." % (s, o, r),
        lambda c, p, o: imp(allo(lambda p, o: imp(o, p))(c, p, o), rm),
    ),
    "sand": (
        lambda s, o: "Suppose that %s and %s. Then %s." % (s, o, r),
        lambda c, p, o: imp(allo(lambda p, o: "(%s) and (%s)" % (p, o))(c, p, o), rm),
    ),
    "ifand": (
        lambda s, o: "If %s and %s, then %s." % (s, o, r),
        lambda c, p, o: imp(allo(lambda p, o: "(%s) and (%s)" % (p, o))(c, p, o), rm),
    ),
    "such": (
        lambda s, o: "Then there is an integer $t>b$ such that %s if and only if %s." % (s, o),
        lambda c, p, o: "any(t>b for t in D) and " + allo(iff)(c, p, o),
    ),
    # (what has no meaning: the letter outside of its phrase)
    "xif": (lambda s, o: "If %s, then %s." % (s, o), None),
    "xiff": (lambda s, o: "Then %s if and only if %s." % (o, s), None),
    "xpost": (lambda s, o: "Then %s if %s." % (o, s), None),
    "xsiff": (lambda s, o: "Suppose that %s if and only if %s. Then %s." % (o, s, r), None),
    "xsif": (lambda s, o: "Suppose that if %s, then %s. Then %s." % (s, o, r), None),
    "xsand": (lambda s, o: "Suppose that %s and %s. Then %s." % (o, s, r), None),
    "xand": (lambda s, o: "Then %s and %s." % (o, s), None),
    "xifand": (lambda s, o: "If %s and %s, then %s." % (o, s, r), None),
}


# ---- the value of a reading in a model
def val(t, e):
    k = t[0]
    if k == "lit":
        return t[1]
    if k == "var":
        return e[t[1]]
    if k == "op":
        x, y = val(t[2], e), val(t[3], e)
        return x + y if t[1] == "+" else x - y if t[1] == "-" else x * y
    if k == "abs":
        return abs(val(t[1], e))
    if k == "pow":
        n = val(t[2], e)
        if n < 0:
            raise Bad("power")
        return val(t[1], e) ** n
    raise Bad("value " + k)


def conj(h):
    return conj(h[1]) + conj(h[2]) if h and h[0] == "and" else [h] if h else []


PIN = {1: "a", 2: "b", 3: "c"}
FREE = {}


def free(t):
    """the variables that a part names and does not bind"""
    k = id(t)
    if k in FREE:
        return FREE[k][1]
    if not isinstance(t, tuple) or not t:
        r = frozenset()
    elif t[0] == "var":
        r = frozenset([t[1]])
    elif t[0] == "app":
        r = frozenset([t[1]]) | free(t[2])
    elif t[0] in ("\\forall", "\\exists"):
        r = ((free(t[3]) if t[3] else frozenset()) | free(t[4])) - {t[1]}
    else:
        r = frozenset().union(*[free(x) for x in t[1:] if isinstance(x, tuple)])
    FREE[k] = (t, r)
    return r


MEMO = {}


def ev(f, e, m, top=True):
    if top or f[0] not in ("\\forall", "\\exists"):
        return ev0(f, e, m, top)
    key = (id(f), tuple((v, e.get(v)) for v in sorted(free(f))))
    r = MEMO.get(key)
    if r is None:
        r = MEMO[key] = ev0(f, e, m, False)
    return r


def ev0(f, e, m, top=True):
    k = f[0]
    if k == "true":
        return True
    if k == "not":
        return not ev(f[1], e, m, False)
    if k == "and":
        return ev(f[1], e, m, False) and ev(f[2], e, m, False)
    if k == "or":
        return ev(f[1], e, m, False) or ev(f[2], e, m, False)
    if k == "imp":
        return not ev(f[1], e, m, False) or ev(f[2], e, m, top)
    if k == "iff":
        return ev(f[1], e, m, False) == ev(f[2], e, m, False)
    if k in ("\\forall", "\\exists"):
        _, v, ty, h, b = f
        who = None
        if k == "\\forall" and top:
            for x in conj(h):
                if x[0] == "rel" and x[1] == "<" and x[2][0] == "lit" and x[3] == ("var", v):
                    who = PIN.get(x[2][1], who)
                if x[0] == "holds" and x[1][0] == "app" and x[1][1] == v and x[1][2] in (("lit", 4), ("lit", 5)):
                    who = "A" if x[1][2][1] == 4 else "B"
        if who:
            e2 = {**e, v: m[who]}
            return (not ev(h, e2, m, False)) or ev(b, e2, m, True)
        if "Prop" in ty:
            raise Bad("set variable")
        for x in (conj(h) if h else []) + (conj(b) if k == "\\exists" else []):
            if x[0] == "rel" and x[1] == "=":
                for l, t in ((x[2], x[3]), (x[3], x[2])):
                    if l == ("var", v) and v not in free(t):
                        e2 = {**e, v: val(t, e)}
                        hh = h is None or ev(h, e2, m, False)
                        return (not hh or ev(b, e2, m, top)) if k == "\\forall" else (hh and ev(b, e2, m, False))
        if k == "\\forall":
            return all((h is not None and not ev(h, {**e, v: u}, m, False)) or ev(b, {**e, v: u}, m, top) for u in D)
        return any((h is None or ev(h, {**e, v: u}, m, False)) and ev(b, {**e, v: u}, m, False) for u in D)
    if k == "holds":
        l = f[1]
        if l[0] == "app" and isinstance(e.get(l[1]), frozenset):
            return val(l[2], e) in e[l[1]]
        raise Bad("holds " + str(l)[:60])
    if k == "num":
        x = val(f[2], e)
        return x >= 0 if f[1] == "\\mathbb{N}" else True
    if k == "rel":
        x, y = val(f[2], e), val(f[3], e)
        return x < y if f[1] == "<" else x <= y if f[1] == "\\le" else x == y
    raise Bad(k)


# ---- the meanings
@lru_cache(None)
def div(x, y):
    return any(y == x * t for t in D)


@lru_cache(None)
def even(x):
    return any(x == 2 * t for t in D)


@lru_cache(None)
def prime(x):
    return x >= 2 and all(not (s >= 0 and t >= 0 and s * t == x) or s == 1 or t == 1 for s in D for t in D)


@lru_cache(None)
def square(x):
    return any(x == t * t for t in D)


rng = random.Random(5)
MODELS = []
for _ in range(40):
    MODELS.append(
        dict(
            a=rng.choice([2, 3, 4, 6]),
            b=rng.choice([3, 4, 5, 6, 8]),
            c=rng.choice([4, 5, 6, 8]),
            A=frozenset([4] + rng.sample(list(D), rng.randint(0, 4))),
            B=frozenset([5] + rng.sample(list(D), rng.randint(0, 5))),
        )
    )
G = dict(D=D, div=div, even=even, prime=prime, square=square, all=all, any=any, abs=abs, bool=bool)


def capitals(t):
    return re.sub(r"(^|(?<=\. ))([a-z])", lambda m: m.group(2).upper(), t)


def sentences():
    """(the theorem, its meaning or None)"""
    for sw, n, sm in S:
        for p1, p2, pm in Pr:
            for form, mean in POS.values():
                me = (
                    None
                    if pm is None
                    else mean(
                        re.sub(
                            r"P\(((?:[^()]|\([^()]*\))*)\)",
                            lambda q: "(" + re.sub(r"\bX\b", "(" + q.group(1) + ")", pm) + ")",
                            sm,
                        )
                    )
                )
                yield CTX + capitals(form(sw + " " + (p1 if n == 1 else p2))), me
    for sw, co, letter in SO:
        for p1, p2, pm in Pr:
            if pm is None:
                continue
            for form, mean in OWN.values():
                yield (
                    CTX + capitals(form(sw + " " + p1, "$%s+a>c$" % letter)),
                    mean and mean(co, "(" + re.sub(r"\bX\b", "d", pm) + ")", "(d+a>c)"),
                )


def judge(meaning, claims):
    MEMO.clear()
    FREE.clear()
    if meaning is None:
        return "guess"
    try:
        fs = [Parser(c).whole() for c in claims]
        code = compile(meaning, "<meaning>", "eval")
        return "right" if all(bool(eval(code, {**G, **m})) == all(ev(f, {}, m) for f in fs) for m in MODELS) else "wrong"
    except Bad:
        return "odd"


def test(read, part=slice(None)):
    cases = list(sentences())[part]
    for (text, me), r in zip(cases, read([c[0] for c in cases])):
        yield (judge(me, r["claims"]) if r["read"] else "unread"), text[len(CTX) :], r["claims"]
