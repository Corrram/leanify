"""Readings of `leanify check --claims` as trees, up to the names of bound letters, the order of conjuncts, and the ways to write a range
(`\\forall z\\in\\mathbb{N}`, `\\forall z\\in\\mathbb{Z}\\text{ with }0\\le z`, `z\\in\\mathbb{N}\\Rightarrow`)."""

import functools
import hashlib
import itertools
import re


def top(s, sep):
    """The parts of s between the separators at the top level."""
    out = []
    d = 0
    i = 0
    j = 0
    n = len(s)
    while i < n:
        if s.startswith("\\{", i):
            d += 1
            i += 2
            continue
        if s.startswith("\\}", i):
            d -= 1
            i += 2
            continue
        if s.startswith("\\begin{", i):
            d += 1
            i = s.index("}", i) + 1
            continue
        if s.startswith("\\end{", i):
            d -= 1
            i = s.index("}", i) + 1
            continue
        c = s[i]
        if c in "({[":
            d += 1
        elif c in ")}]":
            d -= 1
        elif d == 0 and s.startswith(sep, i):
            out.append(s[j:i])
            i += len(sep)
            j = i
            continue
        elif s.startswith("\\,", i):
            # a thin space is no comma
            i += 2
            continue
        i += 1
    out.append(s[j:])
    return out


def strip(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        d = 0
        for k, c in enumerate(s):
            d += (c == "(") - (c == ")")
            if d == 0:
                break
        if k < len(s) - 1:
            break
        s = s[1:-1].strip()
    return s


Q = re.compile(r"(?:\\(forall|exists) |\\text\{for (almost every) \})(\w)\\in ")


def quants(s):
    """The number of quantifiers of s outside every bracket."""
    d = 0
    n = 0
    i = 0
    while i < len(s):
        if s.startswith("\\{", i):
            d += 1
            i += 2
            continue
        if s.startswith("\\}", i):
            d -= 1
            i += 2
            continue
        if s[i] in "({[":
            d += 1
        elif s[i] in ")}]":
            d -= 1
        elif d == 0 and Q.match(s, i):
            n += 1
        i += 1
    return n


def split(s, sep):
    """The parts of s between the separators at the top level. What stands behind a quantifier belongs to it."""
    ps = top(s, sep)
    for i, p in enumerate(ps[:-1]):
        if quants(p):
            return ps[:i] + [sep.join(ps[i:])]
    return ps


def head(s):
    """`Q v∈T[ with C], B` as (T, C or None, B). A condition that is itself quantified takes as many commas as it has quantifiers."""
    ps = top(s, ",\\ ")
    T, w, c = ps[0].partition("\\text{ with }") if "\\text{ with }" in ps[0] else (ps[0], "", "")
    if not w:
        return T.strip(), None, ",\\ ".join(ps[1:])
    need = quants(c)
    j = 0
    while need > 0 and j + 1 < len(ps):
        j += 1
        need += quants(ps[j]) - 1
    return T.strip(), ",\\ ".join([c] + ps[1 : j + 1]), ",\\ ".join(ps[j + 1 :])


def beta(s):
    """`(d\\mapsto BODY)(ARG)` as BODY with ARG."""
    i = 0
    while True:
        i = s.find("(d\\mapsto ", i)
        if i < 0:
            return s
        d = 0
        for j in range(i, len(s)):
            d += (s[j] == "(") - (s[j] == ")")
            if d == 0:
                break
        if j + 1 < len(s) and s[j + 1] == "(":
            d = 0
            for k in range(j + 1, len(s)):
                d += (s[k] == "(") - (s[k] == ")")
                if d == 0:
                    break
            body = s[i + 10 : j]
            arg = s[j + 2 : k]
            s = s[:i] + "(" + letters(body, lambda c: arg if c == "d" else c) + ")" + s[k + 1 :]
            i = 0
            continue
        i += 1


WORD = re.compile(r"\\(?:operatorname|mathbb|mathrm|mathcal|mathfrak|text|begin|end)\{[^{}]*\}|\\[A-Za-z]+|[A-Za-z]+")


def letters(s, f):
    """f on every letter of s that stands alone (no command, no name, no word)."""
    return WORD.sub(lambda m: f(m.group(0)) if len(m.group(0)) == 1 else m.group(0), s)


def ren(s, env):
    """The bound letters of an atom by their numbers."""
    return letters(s, lambda c: env.get(c, c))


# the letter of a limit, a sum, a supremum, and that of a set
OPERATOR = re.compile(r"_\{([a-z])(?=\\to|=|\\in )")
OF_SET = re.compile(r"\\\{([a-z])(?= : \1\\in )")
# that of a statement inside an object: `\max\{x\in \mathbb{R} : \exists i\in \mathbb{Z} (…), …\}`
INSIDE = re.compile(r"(?:\\(?:iota|exists|forall) |\\\{)([a-z])(?=\\in )")
# and that of an integral
UNDER = re.compile(r"\\,d([a-z])(?![A-Za-z])")


def atom(s, env):
    """An atom with its bound letters numbered; the letter of a map `z\\mapsto …` is `d`, those of limits, sums, integrals and sets are `big0`, `big1`, …"""
    own = [c for c in dict.fromkeys(OPERATOR.findall(s) + OF_SET.findall(s) + INSIDE.findall(s) + UNDER.findall(s)) if c not in env]
    s = letters(UNDER.sub(r"\\,\\mathrm{d}\1", s), lambda c: f"big{own.index(c)}" if c in own else c)
    while True:
        m = re.search(r"(?<![A-Za-z\\])([a-ce-z])\\mapsto ", s)
        if not m:
            break
        # the scope of the map ends at the bracket that closes around it
        i = m.end()
        d = 0
        j = i
        while j < len(s):
            if s[j] in "({[":
                d += 1
            elif s[j] in ")}]":
                d -= 1
                if d < 0:
                    break
            j += 1
        body = letters(s[i:j], lambda c: "d" if c == m.group(1) else c)
        s = s[: m.start()] + "d\\mapsto " + body + s[j:]
    return beta(ren(s, env))


def cond(s, env, k):
    """The conditions of a range, as a set."""
    t = tree(s, env, k)
    return conj(t)


def conj(t):
    return t[1] if t[0] == "and" else frozenset() if t == ("top",) else frozenset([t])


def mk(cs):
    cs = frozenset().union(*[conj(c) for c in cs]) if cs else frozenset()
    return ("top",) if not cs else next(iter(cs)) if len(cs) == 1 else ("and", cs)


# (with numbers as its ends: a letter there would have to be renamed)
INTERVAL = re.compile(r"([\[(])(-?\d+|-\\infty),(-?\d+|\\infty)([\])])")


def kind(T, v):
    """A range as conditions on real numbers."""
    if T == "\\mathbb{N}":
        return [("a", v + "\\in \\mathbb{Z}"), ("a", "0\\le " + v)]
    if T == "\\mathbb{Z}":
        return [("a", v + "\\in \\mathbb{Z}")]
    if m := INTERVAL.fullmatch(T):
        low = [] if m[2] == "-\\infty" else [("a", m[2] + ("\\le " if m[1] == "[" else "<") + v)]
        high = [] if m[3] == "\\infty" else [("a", v + ("\\le " if m[4] == "]" else "<") + m[3])]
        return low + high
    return []


# a bound of a letter that says more than `0\\le v`
ABOVE = re.compile(r"(?:[1-9]\d*(?:\\le |<)|0<)(v\d+)")


def sharp(cs):
    """Conditions without `0\\le v` beside `1\\le v`: the natural numbers from 1 on are the integers from 1 on."""
    above = {m[1] for c in cs if c[0] == "a" and (m := ABOVE.fullmatch(c[1]))}
    return frozenset(c for c in cs if not (c[0] == "a" and c[1].startswith("0\\le ") and c[1][5:] in above))


def imp(cs, b):
    """`cs ⇒ b`, without what `b` says of `cs` again: `n∈ℕ ⇒ n∈ℕ ∧ A` as `n∈ℕ ⇒ A`."""
    b = mk([c for c in conj(b) if c not in cs])
    if b == ("top",):
        return b
    if b[0] == "imp":
        return ("imp", sharp(cs | b[1]), b[2])
    return ("imp", sharp(cs), b) if cs else b


def tree(s, env=None, k=0):
    env = env or {}
    s = strip(s)
    m = Q.match(s)
    if m:
        T, c, body = head(s[m.end() :])
        v = f"v{k}"
        e = {**env, m.group(3): v}
        cs = mk([mk(kind(T, v))] + ([tree(c, e, k + 1)] if c else []))
        b = tree(body, e, k + 1)
        T = "\\mathbb{R}" if T in ("\\mathbb{N}", "\\mathbb{Z}") or INTERVAL.fullmatch(T) else ren(T, env)
        if m.group(2):
            return ("ae", T, imp(conj(cs), b))
        if m.group(1) == "forall":
            return ("all", T, imp(conj(cs), b)) if b != ("top",) else b
        return ("ex", T, mk([*sharp(conj(mk([cs, b])))]))
    for sep, name in (("\\Leftrightarrow ", "iff"), ("\\Rightarrow ", "imp")):
        ps = split(s, sep)
        if len(ps) > 1:
            if name == "imp":
                return imp(cond(ps[0], env, k), tree(sep.join(ps[1:]), env, k))
            return ("iff",) + tuple(tree(p, env, k) for p in ps)
    ps = split(s, "\\lor ")
    if len(ps) > 1:
        return ("or", frozenset(tree(p, env, k) for p in ps))
    ps = split(s, "\\land ")
    if len(ps) > 1:
        return mk([tree(p, env, k) for p in ps])
    if s.startswith("\\neg "):
        return ("not", tree(s[5:], env, k))
    if s == "\\top":
        return ("top",)
    ps = top(s, "\\text{ on }")
    if len(ps) == 2 and ps[1] == "\\mathbb{R}":
        return ("on", atom(ps[0], env), cond("\\top", env, k + 1))
    if len(ps) == 2 and ps[1].startswith("\\{"):
        v, _, c = ps[1][2:-2].partition(":")
        return ("on", atom(ps[0], env), cond(c, {**env, v: "d"}, k + 1))
    m = re.match(r"(.*)\\in \\mathbb\{N\}$", s)
    if m:
        t = ren(strip(m.group(1)), env)
        return mk([("a", t + "\\in \\mathbb{Z}"), ("a", "0\\le " + t)])
    # `\#\{y : C\}=\infty`: there are infinitely many
    m = re.fullmatch(r"\\#\\\{(\w) : (.*)\\\}=\\infty", s)
    if m:
        return ("many", tree(m.group(2), {**env, m.group(1): f"v{k}"}, k + 1))
    # an integral over a set: `\operatorname{Int}(x)(y\mapsto C)`
    m = re.match(r"\\operatorname\{(\w+)\}(.*)$", s)
    if m and "\\mapsto" in s:
        args = []
        r = m.group(2)
        while r.startswith("("):
            d = 0
            for j, c in enumerate(r):
                d += (c == "(") - (c == ")")
                if d == 0:
                    break
            args.append(r[1:j])
            r = r[j + 1 :]
        if not r and args:
            out = []
            for a in args:
                lm = re.match(r"(\w)\\mapsto (.*)$", a)
                if lm and re.search(r"\\le|<|\\in|\\top|\\land", lm.group(2)):
                    out.append(("dom", cond(lm.group(2), {**env, lm.group(1): "d"}, k + 1)))
                elif lm:
                    out.append(("fn", atom(lm.group(2), {**env, lm.group(1): "d"})))
                else:
                    out.append(("t", atom(a, env)))
            return ("app", m.group(1)) + tuple(out)
    return ("a", atom(s, env))


def front_of(s):
    """The variables in front of a reading, each with the text that binds it, and the rest."""
    front = []
    while True:
        s = strip(s)
        m = Q.match(s)
        if not m or m.group(1) != "forall":
            return front, s
        _, _, body = head(s[m.end() :])
        front.append((m.group(3), s[: len(s) - len(body)]))
        s = body


def gathered(s):
    """The variables in front of a reading with their ranges, and the rest with all conditions on them in front of it. A hypothesis between
    two variables (`∀x, H ⇒ ∀y, A`) is one of the conditions."""
    kinds, conditions = [], []
    while True:
        front, s = front_of(s)
        for v, text in front:
            T, c, _ = head(text[Q.match(text).end() :])
            kinds.append(f"\\forall {v}\\in {T},\\ ")
            conditions += [c] if c else []
        two = len(split(s, "\\Leftrightarrow ")) > 1
        parts = [s] if two else split(s, "\\Rightarrow ")
        m = Q.match(strip(parts[-1]))
        if len(parts) == 1 or not m or m.group(1) != "forall":
            return kinds, "".join(f"({c})\\Rightarrow " for c in conditions) + (f"({s})" if two else s)
        conditions += parts[:-1]
        s = parts[-1]


def orders(s):
    """A reading with the variables in front of it in every order, and the conditions on them after these."""
    kinds, rest = gathered(s)
    yield s
    for order in itertools.permutations(kinds) if len(kinds) <= 5 else [kinds]:
        yield "".join(order) + rest


def equal(c, d):
    """Whether two readings say the same, up to the names of bound letters, the order of the variables in front and that of conditions."""
    kinds, rest = gathered(d)
    forms = (plain(d), plain("".join(kinds) + rest))
    return any(plain(o) in forms for o in orders(c))


def needed(s):
    """A reading without the variables in front of it that the claim does not name, and without what the hypotheses say of these alone: a
    sentence that binds a letter of the theorem again (`there is an integer $n$ …`) has the older one in front of it."""
    front, s = front_of(s)
    parts = top(s, "\\Rightarrow ")
    k = next((i for i, p in enumerate(parts) if Q.match(p)), len(parts) - 1)
    hyps, claim = [top(h, "\\land ") for h in parts[:k]], "\\Rightarrow ".join(parts[k:])
    bound = [v for v, _ in front]

    def names(t, before=len(front)):
        return set(bound[:before]) & set(WORD.findall(t))

    used, more = set(), names(claim)
    while more - used:
        used |= more
        more = set().union(*(names(c) for h in hyps for c in h if names(c) & used))
        more |= set().union(*(names(t, i) for i, (v, t) in enumerate(front) if v in used))
    kept = [[c for c in h if not names(c) or names(c) & used] for h in hyps]
    return "".join(t for v, t in front if v in used) + "\\Rightarrow ".join(["\\land ".join(h) for h in kept if h] + [claim])


def outer(s):
    """The binders in front of a reading, down to the last function: (the number of functions, their conditions and hypotheses, the claim). Sets are
    named `S, T`, functions `F, G, H`, and numbers bound in front of a function `A, B`."""
    env = {}
    cs = []
    fs = [*"FGHKLM", *(f"F{i}" for i in range(20))]
    ss = [*"STUV", *(f"S{i}" for i in range(20))]
    ns = [*"ABCD", *(f"A{i}" for i in range(20))]
    s = strip(s)
    nf = 0
    while True:
        m = Q.match(s)
        if not m or m.group(1) != "forall":
            break
        T, c, body = head(s[m.end() :])
        if not re.search(r"\\to(?![a-z])", T):
            if not re.match(
                r"(?:\\forall \w\\in \\mathbb\{R\}(?:\\text\{ with \}[^,]*)?,\\ )*\\forall \w\\in \\mathbb\{R\}\\to ",
                strip(body),
            ):
                break
            if not T.startswith("\\mathbb{R}"):
                break
            env = {**env, m.group(3): ns.pop(0)}
        elif "Prop" in T:
            env = {**env, m.group(3): ss.pop(0)}
        else:
            env = {**env, m.group(3): fs.pop(0)}
            nf += 1
        if c:
            cs.append(tree(c, env, 0))
        s = strip(body)
    t = tree(s, env, 0)
    if t[0] == "imp":
        cs.append(mk([("and", t[1])]))
        t = t[2]
    return nf, conj(mk(cs)), t


def shift(t, k):
    """A tree with its letters from `vk` on numbered one higher, as they are behind one more quantifier."""
    if isinstance(t, str):
        return LETTER.sub(lambda m: f"v{int(m[0][1:]) + 1}" if int(m[0][1:]) >= k else m[0], t)
    return type(t)(shift(u, k) for u in t)


def flat(t, k=0):
    """A tree with its conditions at the last of the variables after them: `∀x (C ⇒ ∀y (D ⇒ A))` as `∀x ∀y (C ∧ D ⇒ A)`. `k` as in `tree`."""
    if isinstance(t, frozenset):
        return frozenset(flat(u, k) for u in t)
    if t[0] == "imp":
        cs, b = flat(t[1], k), flat(t[2], k)
        return ("all", b[1], flat(imp(shift(cs, k), b[2]), k + 1)) if b[0] == "all" else imp(cs, b)
    if t[0] in ("all", "ex", "ae", "many"):
        return (*t[:-1], flat(t[-1], k + 1))
    return (t[0], *(flat(u, k) for u in t[1:])) if t[0] in ("and", "or", "not", "iff") else t


def plain(s):
    """A reading for the comparison with another one: the number of functions, and the rest as `flat` has it."""
    nf, cs, t = outer(s)
    return nf, flat(imp(cs, t))


def show(t):
    if t[0] == "a":
        return t[1]
    if t[0] == "and":
        return "(" + " & ".join(sorted(map(show, t[1]))) + ")"
    if t[0] == "imp":
        return "[" + " & ".join(sorted(map(show, t[1]))) + " => " + show(t[2]) + "]"
    if t[0] == "many":
        return "many " + show(t[1])
    if t[0] in ("all", "ex", "ae"):
        return t[0] + "(" + t[1].replace("\\mathbb", "") + ") " + show(t[2])
    if t[0] == "on":
        return t[1] + " ON " + (" & ".join(sorted(map(show, t[2]))) or "ALL")
    if t[0] == "not":
        return "NOT " + show(t[1])
    if t[0] == "or":
        return "(" + " | ".join(sorted(map(show, t[1]))) + ")"
    return str(t)


def text(t):
    """A tree as a text that does not depend on the order of its sets."""
    if isinstance(t, frozenset):
        return "{" + " ".join(sorted(map(text, t))) + "}"
    return "(" + " ".join(map(text, t)) + ")" if isinstance(t, tuple) else str(t)


LETTER = re.compile(r"v\d+")
VALUES, MODELS = ("1", "2", "3"), 200
ALL = (1 << MODELS) - 1


@functools.lru_cache(1 << 18)
def chance(form, fact):
    """The models in which a fact holds. How often the facts of one form (`v0<v1`) hold is by chance as well, so that a statement for all letters
    is true in some models and a statement about one letter false in some."""
    number = lambda model, s: hashlib.blake2b(f"{model} {s}".encode(), digest_size=1).digest()[0]
    return sum(1 << m for m in range(MODELS) if number(m, fact) < (12, 70, 128, 186, 244)[number(m, "form " + form) % 5])


@functools.lru_cache(1 << 16)
def words(t):
    """A fact as a text, its form, and the letters in it."""
    s = text(t)
    return s, LETTER.sub("", s), frozenset(LETTER.findall(s))


def holds(t, env, k=0):
    """The models in which a tree holds, as the bits of a number: a letter stands for one of the `VALUES` of its type, and each fact about them is
    true or false by chance. `k` is the number of the next bound letter, as in `tree`."""
    if t[0] == "top":
        return ALL
    if t[0] in ("and", "or"):
        every = t[0] == "and"
        found = ALL if every else 0
        for u in t[1]:
            found = found & holds(u, env, k) if every else found | holds(u, env, k)
        return found
    if t[0] == "not":
        return ALL & ~holds(t[1], env, k)
    if t[0] == "imp":
        found = ALL
        for u in t[1]:
            found &= holds(u, env, k)
        return ALL & ~found | holds(t[2], env, k)
    if t[0] == "iff":
        sides = [holds(u, env, k) for u in t[1:]]
        both = none = ALL
        for side in sides:
            both, none = both & side, none & ~side
        return both | none
    if t[0] in ("all", "ex", "ae", "many"):
        kind, body = ("", t[1]) if t[0] == "many" else t[1:]
        v = f"v{k}"
        every, some, two = ALL, 0, 0
        for x in VALUES if v in words(body)[2] else VALUES[:1]:
            found = holds(body, {**env, v: f"{kind}{x}"}, k + 1)
            every, two, some = every & found, two | some & found, some | found
        return some if t[0] == "ex" else two if t[0] == "many" else every
    fact, form, _ = words(t)
    return chance(form, LETTER.sub(lambda m: env.get(m.group(), m.group()), fact))


def spread(t, k=0):
    """A tree with each of several statements for all large `n` by itself: `∃N ∀n≥N (A ∧ B)` says the same as `∃N ∀n≥N A` and `∃N ∀n≥N B`,
    but not in every model of `holds`, which does not know the order of the numbers. `k` as in `tree`."""
    if t[0] in ("all", "ex", "ae"):
        t = (t[0], t[1], spread(t[2], k + 1))
    elif t[0] == "many":
        t = ("many", spread(t[1], k + 1))
    elif t[0] == "and":
        t = mk([spread(u, k) for u in t[1]])
    elif t[0] == "or":
        t = ("or", frozenset(spread(u, k) for u in t[1]))
    elif t[0] == "imp":
        t = imp(conj(mk([spread(u, k) for u in t[1]])), spread(t[2], k))
    elif t[0] in ("not", "iff"):
        t = (t[0],) + tuple(spread(u, k) for u in t[1:])
    if t[0] == "ex" and t[2][0] == "all" and t[2][2][0] == "imp":
        T, (_, U, (_, conditions, b)) = t[1:]
        if ("a", f"v{k}\\le v{k + 1}") in conditions and f"v{k}" not in LETTER.findall(text(b)):
            return mk([("ex", T, ("all", U, imp(conditions, part))) for part in conj(b)])
    return t


def compared(cs, ds):
    """`right` if two lists of claims (as printed, or as trees) say the same by logic alone (`∀x ∀y` and `∀y ∀x`; two claims and one claim with
    `and`): they hold in the same models. `skipped` if they hold in every model: so do any two statements that are always true."""
    if len(cs) == len(ds) and all(isinstance(c, str) for c in cs + ds) and all(map(equal, cs, ds)):
        return "right"
    trees = [[tree(c) if isinstance(c, str) else c for c in claims] for claims in (cs, ds)]
    models = [functools.reduce(lambda found, t: found & holds(spread(t), {}), ts, ALL) for ts in trees]
    return "wrong" if models[0] != models[1] else "skipped" if models[1] == ALL else "right"
