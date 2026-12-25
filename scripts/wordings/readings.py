"""Readings of `leanify check --claims` as trees, up to the names of bound letters, the order of conjuncts, and the ways to write a range
(`\\forall z\\in\\mathbb{N}`, `\\forall z\\in\\mathbb{Z}\\text{ with }0\\le z`, `z\\in\\mathbb{N}\\Rightarrow`)."""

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


def atom(s, env):
    """An atom with its bound letters numbered; the letter of a map `z\\mapsto …` is `d`."""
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


def kind(T, v):
    """A range as conditions on real numbers."""
    if T == "\\mathbb{N}":
        return [("a", v + "\\in \\mathbb{Z}"), ("a", "0\\le " + v)]
    if T == "\\mathbb{Z}":
        return [("a", v + "\\in \\mathbb{Z}")]
    return []


def imp(cs, b):
    if b == ("top",):
        return b
    if b[0] == "imp":
        return ("imp", cs | b[1], b[2])
    return ("imp", cs, b) if cs else b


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
        T = "\\mathbb{R}" if T in ("\\mathbb{N}", "\\mathbb{Z}") else T
        if m.group(2):
            return ("ae", T, imp(conj(cs), b))
        if m.group(1) == "forall":
            return ("all", T, imp(conj(cs), b)) if b != ("top",) else b
        return ("ex", T, mk([cs, b]))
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
    if len(ps) == 2 and ps[1].startswith("\\{"):
        v, _, c = ps[1][2:-2].partition(":")
        return ("on", atom(ps[0], env), cond(c, {**env, v: "d"}, k + 1))
    m = re.match(r"(.*)\\in \\mathbb\{N\}$", s)
    if m:
        t = ren(strip(m.group(1)), env)
        return mk([("a", t + "\\in \\mathbb{Z}"), ("a", "0\\le " + t)])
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


def orders(s):
    """A reading with the variables in front of it in every order, and the conditions on them after these."""
    front, body = front_of(s)
    yield s
    if len(front) > 4:
        return
    kinds, conditions = [], ""
    for v, text in front:
        T, c, _ = head(text[Q.match(text).end() :])
        kinds.append(f"\\forall {v}\\in {T},\\ ")
        conditions += f"({c})\\Rightarrow " if c else ""
    for order in itertools.permutations(kinds):
        yield "".join(order) + conditions + body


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
    fs = list("FGHKLM")
    ss = list("STUV")
    ns = list("ABCD")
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


def flat(t):
    """A tree with the conditions on the variables in front of it at the last of them: `∀x (C ⇒ ∀y (D ⇒ A))` as `∀x ∀y (C ∧ D ⇒ A)`."""
    if t[0] == "imp" and t[2][0] == "all":
        return ("all", t[2][1], flat(imp(t[1], t[2][2])))
    return ("all", t[1], flat(t[2])) if t[0] == "all" else t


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
    if t[0] in ("all", "ex", "ae"):
        return t[0] + "(" + t[1].replace("\\mathbb", "") + ") " + show(t[2])
    if t[0] == "on":
        return t[1] + " ON " + (" & ".join(sorted(map(show, t[2]))) or "ALL")
    if t[0] == "not":
        return "NOT " + show(t[1])
    if t[0] == "or":
        return "(" + " | ".join(sorted(map(show, t[1]))) + ")"
    return str(t)
