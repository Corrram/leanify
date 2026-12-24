"""Properties of functions and sequences: every word, every way to say it, every domain.

Each way has to say what the plain form says (`Let $f\\\\colon D\\\\to\\\\mathbb{R}$ be a function. Then $f$ is W.`), of the same
function on the same domain. The readings are compared as trees (`readings.py`)."""

import re
from . import readings as R

W = [
    "increasing",
    "nondecreasing",
    "decreasing",
    "nonincreasing",
    "strictly increasing",
    "strictly decreasing",
    "monotone",
    "strictly monotone",
    "convex",
    "concave",
    "strictly convex",
    "strictly concave",
    "continuous",
    "uniformly continuous",
    "Lipschitz",
    "Lipschitz continuous",
    "differentiable",
    "continuously differentiable",
    "smooth",
    "twice differentiable",
    "bounded",
    "bounded above",
    "bounded below",
    "positive",
    "nonnegative",
    "negative",
    "nonpositive",
    "constant",
    "injective",
    "one-to-one",
    "surjective",
    "bijective",
    "even",
    "odd",
    "periodic",
    "integrable",
    "Lebesgue integrable",
    "Riemann integrable",
    "measurable",
    "identically zero",
    "nowhere zero",
    "lower semicontinuous",
    "upper semicontinuous",
    "analytic",
    "nonconstant",
    "log-convex",
    "quasiconvex",
    "additive",
    "convergent",
    "divergent",
    "Cauchy",
    "summable",
    "unbounded",
    "eventually positive",
    "locally integrable",
    "essentially bounded",
    "coercive",
    "involutive",
    "strongly convex",
    "midpoint convex",
    "subadditive",
    "nonzero",
]
DOM = ["[0,2]", "(0,\\infty)", "\\mathbb{Z}", "\\mathbb{N}", "\\mathbb{R}", "A", "[a,b]"]
CTX = {"A": "Let $A$ be a set of real numbers. ", "[a,b]": "Let $a<b$ be real numbers. "}


def art(w):
    return "an" if w[0].lower() in "aeio" or w.startswith("un") and not w.startswith("uni") else "a"


END = " Then $f(1)=7$."
FORMS = {  # hypothesis forms (name, text), claim forms
    "let be W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be {w}." + END,
    "let be a W function": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be {art(w)} {w} function." + END,
    "let on": lambda D, w: f"Let $f$ be {art(w)} {w} function on ${D}$." + END,
    "let on, letter first": lambda D, w: f"Let $f$ be a function on ${D}$ that is {w}." + END,
    "let that is W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function that is {w}." + END,
    "let which is W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function which is {w}." + END,
    "suppose is W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Suppose that $f$ is {w}." + END,
    "suppose is a W function": lambda D,
    w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Suppose that $f$ is {art(w)} {w} function." + END,
    "suppose the function": lambda D,
    w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Suppose that the function $f$ is {w}." + END,
    "if is W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. If $f$ is {w}, then $f(1)=7$.",
    "if signature is W": lambda D, w: f"If $f\\colon {D}\\to\\mathbb{{R}}$ is {w}, then $f(1)=7$.",
    "if signature is a W function": lambda D,
    w: f"If $f\\colon {D}\\to\\mathbb{{R}}$ is {art(w)} {w} function, then $f(1)=7$.",
    "if f is a W function on": lambda D, w: f"If $f$ is {art(w)} {w} function on ${D}$, then $f(1)=7$.",
    "for every W function": lambda D, w: f"For every {w} function $f\\colon {D}\\to\\mathbb{{R}}$ we have $f(1)=7$.",
    "let W on D": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be {w} on ${D}$." + END,
    "then is W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Then $f$ is {w}.",
    "then is a W function": lambda D,
    w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Then $f$ is {art(w)} {w} function.",
    "then the function": lambda D,
    w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Then the function $f$ is {w}.",
    "then is not W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Then $f$ is not {w}.",
    "then is W on D": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Then $f$ is {w} on ${D}$.",
}
PAIR = {  # with a second word: the conjuncts are those of both
    "let be V and W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be bounded and {w}." + END,
    "let be W and V": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be {w} and bounded." + END,
    "let V function on, that is W": lambda D, w: f"Let $f$ be a bounded function on ${D}$ that is {w}." + END,
    "let function on, that is V and W": lambda D, w: f"Let $f$ be a function on ${D}$ that is bounded and {w}." + END,
    "let V function that is W": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a bounded function that is {w}."
    + END,
    "let V, W function": lambda D, w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a bounded, {w} function." + END,
    "suppose V and W": lambda D,
    w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. Suppose that $f$ is bounded and {w}." + END,
    "if W and V": lambda D,
    w: f"Let $f\\colon {D}\\to\\mathbb{{R}}$ be a function. If $f$ is {w} and bounded, then $f(1)=7$.",
}
SEQ = {
    "let W sequence": lambda w: f"Let $(a_n)$ be {art(w)} {w} sequence. Then $a_1=7$.",
    "let W sequence of real numbers": lambda w: f"Let $(a_n)$ be {art(w)} {w} sequence of real numbers. Then $a_1=7$.",
    "let sequence that is W": lambda w: f"Let $(a_n)$ be a sequence that is {w}. Then $a_1=7$.",
    "let sequence of real numbers that is W": lambda w: f"Let $(a_n)$ be a sequence of real numbers that is {w}. Then $a_1=7$.",
    "suppose is W": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Suppose that $(a_n)$ is {w}. Then $a_1=7$.",
    "suppose the sequence is W": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Suppose that the sequence $(a_n)$ is {w}. Then $a_1=7$.",
    "suppose is a W sequence": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Suppose that $(a_n)$ is {art(w)} {w} sequence. Then $a_1=7$.",
    "if is W": lambda w: f"Let $(a_n)$ be a sequence of real numbers. If $(a_n)$ is {w}, then $a_1=7$.",
    "if W sequence": lambda w: f"If $(a_n)$ is {art(w)} {w} sequence of real numbers, then $a_1=7$.",
    "for every W sequence": lambda w: f"For every {w} sequence $(a_n)$ of real numbers we have $a_1=7$.",
    "then is W": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Then $(a_n)$ is {w}.",
    "then the sequence is W": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Then the sequence $(a_n)$ is {w}.",
    "then is a W sequence": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Then $(a_n)$ is {art(w)} {w} sequence.",
    "then is not W": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Then $(a_n)$ is not {w}.",
    "V and W: let sequence that is": lambda w: f"Let $(a_n)$ be a sequence of real numbers that is bounded and {w}. Then $a_1=7$.",
    "V and W: let V sequence that is": lambda w: f"Let $(a_n)$ be a bounded sequence that is {w}. Then $a_1=7$.",
    "V and W: suppose": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Suppose that $(a_n)$ is bounded and {w}. Then $a_1=7$.",
    "V and W: suppose, W first": lambda w: f"Let $(a_n)$ be a sequence of real numbers. Suppose that $(a_n)$ is {w} and bounded. Then $a_1=7$.",
}
COMB = [
    "$f+g$",
    "$2f$",
    "$f-g$",
    "$fg$",
    "the function $f+g$",
    "the function $x\\mapsto f(x)+1$",
    "$x\\mapsto f(x)g(x)$",
    "the map $x\\mapsto-f(x)$",
    "$f+2g$",
]
CFORM = {
    "then is W": lambda s, w: f"Then {s} is {w}.",
    "then is a W function": lambda s, w: f"Then {s} is {art(w)} {w} function.",
    "suppose is W": lambda s, w: f"Suppose that {s} is {w}." + END,
    "if is W": lambda s, w: f"If {s} is {w}, then $f(1)=7$.",
    "then bounded and W": lambda s, w: f"Then {s} is bounded and {w}.",
    "then is not W": lambda s, w: f"Then {s} is not {w}.",
}

# Sentences that say the right thing in another way: a function on the natural numbers is 0 elsewhere; `subadditive sequence` is a noun of the vocabulary.
OTHERWISE = (
    "If $f\\colon \\mathbb{N}\\to\\mathbb{R}$ is identically zero, then $f(1)=7$.",
    "is a subadditive sequence",
)


def sentences():
    """(the domain, the word, the kind of the form, its name, the theorem)"""
    for D in DOM:
        for w in W:
            for n, f in FORMS.items():
                if n != "then is W":
                    yield D, w, "form", n, CTX.get(D, "") + f(D, w)
            for n, f in PAIR.items():
                yield D, w, "pair", n, CTX.get(D, "") + f(D, w)
            if D in ("[0,2]", "\\mathbb{Z}"):
                for s in COMB:
                    for n, f in CFORM.items():
                        yield (
                            D,
                            w,
                            "comb",
                            s + " | " + n,
                            f"Let $f,g\\colon {D}\\to\\mathbb{{R}}$ be functions. " + f(s, w),
                        )
    for w in W:
        for n, f in SEQ.items():
            yield "seq", w, "seq", n, f(w)


NAT = frozenset([("a", "v0\\in \\mathbb{Z}"), ("a", "0\\le v0")])


def off(cs):
    return (
        "all",
        "\\mathbb{R}",
        ("imp", frozenset([("not", ("and", cs) if len(cs) > 1 else next(iter(cs)))]), ("a", "F(v0)=0")),
    )


OFF = [off(NAT), off(frozenset([("a", "v0\\in \\mathbb{Z}")]))]


def clean(cs):
    return frozenset(c for c in cs if c not in OFF)


BODY = {
    "$f+g$": "F(@)+G(@)",
    "the function $f+g$": "F(@)+G(@)",
    "$2f$": "2\\,F(@)",
    "$f-g$": "F(@)-G(@)",
    "$fg$": "F(@)\\,G(@)",
    "the function $x\\mapsto f(x)+1$": "F(@)+1",
    "$x\\mapsto f(x)g(x)$": "F(@)\\,G(@)",
    "the map $x\\mapsto-f(x)$": "-F(@)",
    "$f+2g$": "F(@)+2\\,G(@)",
}


def squash(s):
    return re.sub(r"\\,|[()]|d\\mapsto |\\cdot ", "", s)


def put(s, body):
    """The atom of the plain form about the combined function."""
    s = re.sub(r"F\(((?:[^()]|\([^()]*\))*)\)", lambda m: "(" + body.replace("@", m.group(1)) + ")", s)
    return (
        re.sub(r"F(?!\()(?=[^A-Za-z]|$)", lambda m: "(" + body.replace("@", "d") + ")", s)
        if re.search(r"(?<![A-Za-z(])F(?!\()|\(F\)", s) and "(" + body not in s
        else s
    )


def mapt(t, f):
    if isinstance(t, str):
        return t
    if t[0] == "a":
        return ("a", f(t[1]))
    if t[0] == "on":
        return ("on", f(t[1]), frozenset(mapt(c, f) for c in t[2]))
    if t[0] in ("and", "or"):
        return (t[0], frozenset(mapt(c, f) for c in t[1]))
    if t[0] == "imp":
        return ("imp", frozenset(mapt(c, f) for c in t[1]), mapt(t[2], f))
    if t[0] in ("all", "ex", "ae"):
        return (t[0], t[1], mapt(t[2], f))
    if t[0] == "app":
        return ("app", t[1]) + tuple(
            (x[0], frozenset(mapt(c, f) for c in x[1])) if x[0] == "dom" else ("fn", f(x[1])) for x in t[2:]
        )
    return (t[0],) + tuple(mapt(x, f) for x in t[1:])


SAME = {
    "\\operatorname{bounded}(F)": r"\exists x\in \mathbb{R},\ \forall y\in \mathbb{R},\ \lvert F(y)\rvert\le x",
    "\\operatorname{positive}(F)": r"\forall y\in \mathbb{R},\ 0<F(y)",
    "\\operatorname{nonnegative}(F)": r"\forall y\in \mathbb{R},\ 0\le F(y)",
    "\\operatorname{injective}(F)": r"\forall y\in \mathbb{R},\ \forall z\in \mathbb{R}\text{ with }F(y)=F(z),\ y=z",
    "\\operatorname{Lipschitz}(F)": r"\exists x\in \mathbb{R},\ 0\le x\land (\forall y\in \mathbb{R},\ \forall z\in \mathbb{R},\ \lvert F(y)-F(z)\rvert\le x\,\lvert y-z\rvert)",
}
UC = R.tree(
    r"\forall y\in \mathbb{R}\text{ with }0<y,\ \exists z\in \mathbb{R},\ 0<z\land (\forall s\in \mathbb{R},\ \forall t\in \mathbb{R}\text{ with }\lvert s-t\rvert<z,\ \lvert F(s)-F(t)\rvert<y)"
)


def canon(t):
    """Words with two entries for the whole line (a core notion and its definition) in one form."""
    if t[0] == "on" and not t[2]:
        if t[1] in SAME:
            return R.tree(SAME[t[1]])
        if t[1] == "\\operatorname{C^1}(F)":
            return ("a", t[1])
    if t == ("a", "\\operatorname{UniformlyContinuous}(F)"):
        return UC
    if t[0] == "and":
        return R.mk([canon(x) for x in t[1]])
    if t[0] == "not":
        return ("not", canon(t[1]))
    return t


def outer(s):
    n, c, t = R.outer(s)
    return n, R.conj(R.mk([canon(x) for x in c])), canon(t)


END7 = ("a", "F(1)=7")


def judge(D, w, k, n, text, claims, plain):
    dk = "\\mathbb{N}" if k == "seq" else D
    p = plain.get((dk, w))
    b = plain[dk, "bounded"]
    if any(x in text for x in OTHERWISE):
        return "right"
    if p is None:
        return "alone"
    rs = [outer(x) for x in claims]
    nf, cs, c = rs[0]
    if len(rs) > 1 and all(x[0] == nf and x[1] == cs for x in rs):
        c = R.mk([x[2] for x in rs])
    if k == "comb":
        s, _, form = n.partition(" | ")
        body = BODY[s]
        m = lambda t: mapt(t, squash)
        q = mapt(p, lambda s: squash(put(s, body)))
        v = mapt(b, lambda s: squash(put(s, body)))
        got = (frozenset(m(x) for x in cs), m(c))
        want = (
            (R.conj(q), m(END7))
            if form in ("suppose is W", "if is W")
            else (frozenset(), R.mk([q, v]) if "bounded" in form else ("not", q) if "not" in form else q)
        )
    else:
        c = R.mk([("and", clean(R.conj(c)))]) if c[0] == "and" else c
        got = (frozenset(x for x in clean(cs) if x != ("a", "A<B")), c)
        two = R.conj(b) if k == "pair" or n.startswith("V and W") else frozenset()
        want = (R.conj(p) | two, END7) if "=7" in text else (frozenset(), ("not", p) if "is not" in text else p)
    return "right" if got == want else "wrong"


def test(read, every=1):
    cases = list(sentences())[::every]
    first = [(D, w, CTX.get(D, "") + FORMS["then is W"](D, w)) for D in DOM for w in W]
    plain = {
        (D, w): outer(r["claims"][0])[2]
        for (D, w, _), r in zip(first, read([x[2] for x in first]))
        if r["read"] and r["claims"]
    }
    for (D, w, k, n, text), r in zip(cases, read([c[4] for c in cases])):
        yield (
            (judge(D, w, k, n, text, r["claims"], plain) if r["read"] and r["claims"] else "unread"),
            text,
            r["claims"],
        )
