"""An object is the same object however a statement introduces it.

For each kind of object (a vector, a set, an element of a group, …) the test says one thing of one object and of two, in every
common way to introduce them: `Let $x\\in D$.`, `If $x\\in D$, then …`, `Suppose that …`, `for all $x\\in D$`, `… whenever $x\\in D$`, and
with the noun (`Let $x$ be a vector in $\\mathbb{R}^n$.`, `every vector $x$ in $\\mathbb{R}^n$`), with and without a condition
(`with`, `such that`, `satisfying`, `and`, a sentence of its own). The wordings of one group have one reading, that of the first."""

from . import pairs

# name: the fields, the sentence before it, two letters, the formula that introduces X, the noun (`a vector`, `vectors`, what stands after
# the letter), and a condition and a statement about one object and about two of them
KINDS = {
    "real number": ("", "", "x", "y", r"X\in\mathbb{R}", "a real number", "real numbers", "", "x^2>1", "x^4>1", "x<y", "2x<2y"),
    "integer": ("", "", "m", "n", r"X\in\mathbb{Z}", "an integer", "integers", "", "m^2=4", r"m^3\ne1", "m<n", r"m+1\le n"),
    "complex number": (
        "",
        "",
        "z",
        "w",
        r"X\in\mathbb{C}",
        "a complex number",
        "complex numbers",
        "",
        "|z|=1",
        r"z\ne0",
        r"z\ne w",
        "|z-w|>0",
    ),
    "element of an interval": ("", "", "x", "y", r"X\in[0,1]", "an element", "elements", " of $[0,1]$", r"x\ne0", "x>0", "x<y", "y-x>0"),
    "positive number": ("", "", "a", "b", "X>0", "a positive real number", "positive real numbers", "", "a<1", "a^2<a", "ab=1", "a=1/b"),
    "nonzero number": (
        *("", "", "x", "y", r"X\in\mathbb{R}\setminus\{0\}", "a nonzero real number", "nonzero real numbers", ""),
        *("x<1", "x^2>0", "x<y", r"xy\ne0"),
    ),
    "rational number": ("", "", "q", "r", r"X\in\mathbb{Q}", "", "", "", "q>0", r"q^2\ne2", "q<r", r"q\ne r"),
    "rational number, in words": ("", "", "q", "r", "", "a rational number", "rational numbers", "", "q>0", r"q^2\ne2", "q<r", r"q\ne r"),
    "prime": ("", "", "p", "q", "", "a prime number", "prime numbers", "", r"p\ne2", r"p\ge3", "p<q", r"p+1\le q"),
    "vector": (
        *("", "", "x", "y", r"X\in\mathbb{R}^n", "a vector", "vectors", r" in $\mathbb{R}^n$"),
        *(r"\|x\|=1", r"\|2x\|=2", r"x\ne y", r"\|x-y\|>0"),
    ),
    "vector of a space with a number": (
        *("", "", "u", "v", r"X\in\mathbb{R}^3", "a vector", "vectors", r" in $\mathbb{R}^3$"),
        *(r"\|u\|=1", r"\|2u\|=2", r"u\ne v", r"\|u-v\|>0"),
    ),
    "matrix": (
        *("", "", "A", "B", r"X\in\mathbb{R}^{n\times n}", "", "", ""),
        *(r"\det(A)=1", r"\det(A^\top)=1", "AB=BA", r"\det(AB)=\det(BA)"),
    ),
    "matrix, in words": (
        *("", "", "A", "B", "", r"an $n\times n$ matrix", r"$n\times n$ matrices", ""),
        *(r"\det(A)=1", r"\det(A^\top)=1", "AB=BA", r"\det(AB)=\det(BA)"),
    ),
    "set of numbers": (
        *("", "", "A", "B", r"X\subseteq\mathbb{R}", "a subset", "subsets", r" of $\mathbb{R}$"),
        *(r"0\in A", r"A\ne\emptyset", r"A\subseteq B", r"A\cap B=A"),
    ),
    "function": (
        *("", "", "f", "g", r"X\colon[0,1]\to\mathbb{R}", "a function", "functions", " on $[0,1]$"),
        *("f(0)=1", "f(0)^2=1", "f(1)=g(1)", "f(1)^2=g(1)^2"),
    ),
    "polynomial": ("", "", "p", "q", "", "a polynomial", "polynomials", "", "p(0)=1", "p(0)^2=1", "p(1)=q(1)", "p(1)^2=q(1)^2"),
    "element of a set": (
        *("", "Let $S$ be a set of real numbers.", "x", "y", r"X\in S", "an element", "elements", " of $S$"),
        *("x>0", "x^2>0", "x<y", "2x<2y"),
    ),
    "element of a group": (
        *("types", "Let $G$ be a group.", "g", "h", r"X\in G", "an element", "elements", " of $G$"),
        *("g^2=1", "g^3=g", "gh=hg", "ghg=hg^2"),
    ),
    "subgroup": (
        *("types", "Let $G$ be a group.", "H", "K", "", "a subgroup", "subgroups", " of $G$"),
        *(r"H\ne G", r"1\in H", r"H\subseteq K", r"H\cap K=H"),
    ),
    "point": (
        *("types", "Let $(X,d)$ be a metric space.", "x", "y", r"X\in X", "a point", "points", " of $X$"),
        *("d(x,x)=1", "d(x,x)=0", r"x\ne y", "d(x,y)>0"),
    ),
    "subset of a space": (
        *("types", "Let $X$ be a topological space.", "U", "V", r"X\subseteq X", "a subset", "subsets", " of $X$"),
        *(r"U\ne\emptyset", r"U\cap U=U", r"U\subseteq V", r"U\cap V=U"),
    ),
}
# ({D}: the formula that introduces the objects; {C}: a condition with its words, or nothing; {P}: the condition; {S}: the statement)
BOUND = [
    "Let ${D}${C}. Then ${S}$.",
    "Fix ${D}${C}. Then ${S}$.",
    "For all ${D}${C}, ${S}$.",
    "For all ${D}${C}, we have ${S}$.",
    "For any ${D}${C}, we have ${S}$.",
    "For ${D}${C}, we have ${S}$.",
    "Then ${S}$ for all ${D}${C}.",
    "We have ${S}$ for all ${D}${C}.",
]
BOUND_ONE = ["For every ${D}${C}, ${S}$.", "For each ${D}${C}, we have ${S}$.", "Then ${S}$ for every ${D}${C}."]
ASSUMED = [
    "If ${D}${C}, then ${S}$.",
    "Suppose that ${D}${C}. Then ${S}$.",
    "Assume that ${D}${C}. Then ${S}$.",
    "Whenever ${D}${C}, we have ${S}$.",
    "Then ${S}$ if ${D}${C}.",
    "Then ${S}$ whenever ${D}${C}.",
]
APART = [
    "Let ${D}$. Suppose that ${P}$. Then ${S}$.",
    "Let ${D}$. If ${P}$, then ${S}$.",
    "Let ${D}$. Then ${S}$ if ${P}$.",
    "For all ${D}$, if ${P}$, then ${S}$.",
    "For all ${D}$ we have ${S}$ whenever ${P}$.",
]
# ({X}: the letters; {N}: the noun with its article; {E}: the noun without it, around the letter)
NOUN = [
    "Let {X} be {N}{C}. Then ${S}$.",
    "If {X} is {N}{C}, then ${S}$.",
    "Suppose that {X} is {N}{C}. Then ${S}$.",
    "Then ${S}$ if {X} is {N}{C}.",
    "Then ${S}$ whenever {X} is {N}{C}.",
]
NOUN_ONE = [
    "For every {E}{C}, ${S}$.",
    "For every {E}{C}, we have ${S}$.",
    "For each {E}{C}, ${S}$.",
    "For any {E}{C}, we have ${S}$.",
    "Then ${S}$ for every {E}{C}.",
    "Every {E}{C} satisfies ${S}$.",
    "Fix {A} {E}{C}. Then ${S}$.",
]
NOUN_BARE = ["Let {X} be an arbitrary {N}. Then ${S}$.", "Let {X} be any {N}. Then ${S}$."]
NOUN_ALL = ["For all {E}{C}, ${S}$.", "For all {E}{C}, we have ${S}$.", "Then ${S}$ for all {E}{C}."]
NOUN_APART = [
    "Let {X} be {N}. Suppose that ${P}$. Then ${S}$.",
    "Let {X} be {N}. If ${P}$, then ${S}$.",
    "Let {X} be {N}. Then ${S}$ if ${P}$.",
]
WITH = [" with ${P}$", " such that ${P}$", " satisfying ${P}$"]
AND = [" and ${P}$", " with ${P}$"]


def said(forms, conditions, P, S, **slots):
    """The forms with each wording of the condition P; without a condition for `P=""`."""
    out = []
    for form in forms:
        for c in conditions if P and "{C}" in form else [""]:
            out.append(form.format(C=c.format(P=P), P=P, S=S, **slots))
    return out


def groups():
    """(kind, texts): the statements of a group say the same."""
    for kind, (vocab, before, x, y, intro, noun, plural, tail, p1, s1, p2, s2) in KINDS.items():
        head = (f"%vocab {vocab}\n" if vocab else "") + (before + " " if before else "")
        article, _, bare = noun.partition(" ")
        for P, S, two in (("", s1, False), (p1, s1, False), ("", s2, True), (p2, s2, True)):
            texts = []
            if intro:
                names = [f"{x},{y}"] if two else [x]
                ways = [intro.replace("X", n, 1) for n in names]
                if two:
                    ways.append(intro.replace("X", x, 1) + "$ and $" + intro.replace("X", y, 1))
                for D in ways:
                    # (`$x\in D$ and $y\in D$ with …`: the condition of both, or of the second one)
                    joined = "$ and $" in D
                    texts += said(BOUND + ([] if two else BOUND_ONE), WITH[:1] if joined else WITH, P, S, D=D)
                    texts += said(ASSUMED, AND[:1] if joined else AND, P, S, D=D)
                    texts += said(APART, [], P, S, D=D) if P else []
            if noun and not two:
                E = f"{bare} ${x}${tail}"
                texts += said(NOUN, WITH, P, S, X=f"${x}$", N=noun + tail) + said(NOUN_ONE, WITH, P, S, A=article, E=E)
                texts += said(NOUN_ALL, WITH, P, S, E=f"{plural} ${x}${tail}")
                texts += (
                    said(NOUN_APART, [], P, S, X=f"${x}$", N=noun + tail) if P else said(NOUN_BARE, [], P, S, X=f"${x}$", N=bare + tail)
                )
            elif noun:
                for X in (f"${x}$ and ${y}$", f"${x},{y}$"):
                    forms = [f.replace("{X} is ", "{X} are ") for f in NOUN]
                    texts += said(forms, WITH, P, S, X=X, N=plural + tail) + said(NOUN_ALL, WITH, P, S, E=f"{plural} {X}{tail}")
                    texts += said(NOUN_APART, [], P, S, X=X, N=plural + tail) if P else []
            yield kind, [head + t for t in dict.fromkeys(texts)]


def test(read, every=1):
    cases = [(texts[0], t) for _, texts in groups() for t in texts]
    cases = [c for k, c in enumerate(cases) if k % every == 0]
    texts = list(dict.fromkeys(t for c in cases for t in c))
    res = dict(zip(texts, read(texts)))
    for first, t in cases:
        A, B = res[first], res[t]
        if not B["read"]:
            yield "unread", t, []
        elif A["read"] and pairs.same(A, B):
            yield "right", t, []
        else:
            info = [*B["claims"], "the first wording, " + first + ":", *(w for _, w in A["why"]), *A["claims"]]
            yield "wrong" if A["read"] else "alone", t, info
