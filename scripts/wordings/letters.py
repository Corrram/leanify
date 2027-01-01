"""Letters that the running text has introduced before a theorem.

A letter of a statement is one thing: the statement introduces it itself, or it uses the letter of the text. Each statement stands after a
sentence that introduces one of its letters (`context.SAYS`), letter by letter. It is read as alone, or as after the same sentence in the theorem;
any other reading mixes the two. After a further sentence that says anew what the letter is, and that is not read (`ANEW`), what the text
has said of the letter before does not hold any more: the statement is read as alone or not at all.

A statement that names a letter without introducing it has all that the text says of the letter (`USES`): `Every subgroup of $G$ is finite.`
after `Let $G$ be a finite group.`

Words without a noun do not introduce a letter (`OBJECTS`): `Let $f$ be continuous.` about an `f` of the text or of the theorem says
`Suppose that $f$ is continuous.`

A letter that a sentence of the theorem has introduced itself is not the one of the text in the sentences after it (`TWICE`).

A letter that a statement does not write is unknown after it (`unwritten`), also the one that its reading needs for an object without a letter
(`an odd integer`, `a subgroup of a cyclic group`). An object with such a letter that a sentence introduces before the last sentence of the
statement changes nothing in the reading, whichever letter it is."""

import re
import string

from . import context, pairs, properties, words
from .hypotheses import sentences
from .readings import needed

# what a text says anew of the letter X, and that is not read
ANEW = "Let $X$ be the wibble of the grok."

INTEGER, REAL, SETS = "Let $n>2$ be an integer.", "Let $M>5$ be a real number.", "Let $A$ be a bounded set of real numbers."
GROUP, SPACE = "Let $G$ be a finite group.", "Let $X$ be a compact topological space."
USES = {
    INTEGER: [
        "Every divisor of $n$ is at most $n$.",
        "Every divisor $d$ of $n$ is at most $n$.",
        "There is a prime divisor of $n$.",
        "Some divisor of $n$ is prime.",
        r"For every divisor $d$ of $n$ we have $d\le n$.",
        "Every group of order $n$ is finite.",
        "There is a group of order $n$.",
        "No group of order $n$ is trivial.",
        "Every graph with $n$ vertices is nonempty.",
        "Every graph with $n$ vertices has at most $n^2$ edges.",
        r"Every compact subset of $\mathbb{R}^n$ is closed.",
        r"Every real $n\times n$ matrix $A$ satisfies $\det(A^2)=\det(A)^2$.",
        r"For every real $n\times n$ matrix $A$ we have $\det(A^2)=\det(A)^2$.",
        "Every integer greater than $n$ is positive.",
        "If $m$ is a divisor of $n$, then $m\\le n$.",
        r"For all $x,y\in\mathbb{R}^n$ we have $x+y=y+x$.",
    ],
    REAL: [
        "Every integer greater than $M$ is positive.",
        "There is an integer greater than $M$.",
        "There is no integer $k$ between $M$ and $M$.",
        "Every real number $x$ greater than $M$ is positive.",
        "Every set of real numbers that contains $M$ is nonempty.",
        r"For every $x\ge M$ we have $x>5$.",
        "If $x>M$, then $x>5$.",
    ],
    SETS: [
        "Every subset of $A$ is bounded.",
        "Every subset $B$ of $A$ is bounded.",
        "Every element of $A$ is at most $\\sup A$.",
        "Every finite subset of $A$ is bounded.",
        "No subset of $A$ is unbounded.",
        r"If $x\in A$, then $x\le\sup A$.",
        r"For all $x,y\in A$ we have $x-y\le\sup A-\inf A$.",
    ],
    GROUP: [
        "Every subgroup of $G$ is finite.",
        "Every subgroup $H$ of $G$ is finite.",
        "No subgroup of $G$ is infinite.",
        "Every element of $G$ has finite order.",
        "The order of every subgroup of $G$ divides the order of $G$.",
        r"For all $x,y\in G$ we have $(xy)^{-1}=y^{-1}x^{-1}$.",
        "If $G$ is abelian, then every subgroup of $G$ is normal.",
        "If $H$ is a subgroup of $G$, then $H$ is finite.",
    ],
    SPACE: [
        "Every closed subset of $X$ is compact.",
        "Every closed subset $A$ of $X$ is compact.",
        "If $A$ is a closed subset of $X$, then $A$ is compact.",
        r"Every continuous function $f\colon X\to\mathbb{R}$ is bounded.",
        "The union of two closed subsets of $X$ is closed.",
    ],
}

FUNCTION = properties.W
SEQUENCE = (
    "increasing|nondecreasing|decreasing|nonincreasing|strictly increasing|strictly decreasing|monotone|strictly monotone|bounded|bounded above|"
    "bounded below|unbounded|convergent|divergent|Cauchy|summable|constant|positive|nonnegative|negative|periodic|bounded and increasing|"
    "positive and decreasing|monotone and bounded|increasing and bounded above"
).split("|")
SET = (
    "open|closed|compact|bounded|nonempty|finite|infinite|countable|uncountable|convex|connected|dense|measurable|bounded above|bounded below|empty|"
    "closed and bounded|nonempty and bounded above|nowhere dense|unbounded|at most countable|countably infinite"
).split("|")
NUMBER = "positive|negative|nonnegative|nonzero|nonpositive|irrational|rational|transcendental|algebraic|strictly positive|positive and irrational".split("|")
NATURAL = "positive|even|odd|prime|composite|nonzero|squarefree|perfect|negative|odd and positive|nonnegative|odd and prime".split("|")
MATRIX = (
    "invertible|symmetric|diagonal|orthogonal|singular|diagonalizable|nilpotent|idempotent|positive definite|positive semidefinite|upper triangular|"
    "skew-symmetric|normal|invertible and symmetric"
).split("|")
TOPOLOGY = "compact|connected|Hausdorff|normal|regular|metrizable|separable|path-connected|locally compact|discrete|compact and Hausdorff".split("|")
METRIC = "complete|compact|connected|separable|bounded|totally bounded|discrete|complete and separable".split("|")
GROUPS = "abelian|finite|cyclic|simple|solvable|nilpotent|commutative|infinite|finitely generated|perfect|finite and abelian|nontrivial|trivial".split("|")
RINGS = "commutative|Noetherian|Artinian|reduced|local|simple|finite|nontrivial".split("|")
# the sentence that introduces the object, its name with the verb, the words, and a claim about it
OBJECTS = [
    (r"Let $f\colon\mathbb{R}\to\mathbb{R}$ be a function.", "$f$", FUNCTION, r"$f(0)^2\ge0$"),
    (r"Let $f\colon[0,1]\to\mathbb{R}$ be a function.", "$f$", FUNCTION, r"$f(0)^2\ge0$"),
    (r"Let $f,g\colon\mathbb{R}\to\mathbb{R}$ be functions.", "$f$ and $g$", FUNCTION, r"$(f(0)+g(0))^2\ge0$"),
    ("Let $(a_n)$ be a sequence of real numbers.", "$(a_n)$", SEQUENCE, r"$a_1^2\ge0$"),
    ("Let $A$ be a set of real numbers.", "$A$", SET, r"$A\subseteq\mathbb{R}$"),
    (r"Let $A\subseteq\mathbb{R}^n$.", "$A$", SET, r"$A\subseteq\mathbb{R}^n$"),
    ("Let $A$ and $B$ be sets of real numbers.", "$A$ and $B$", [*SET, "disjoint", "open and disjoint"], r"$A\cap B\subseteq A$"),
    ("Let $x$ be a real number.", "$x$", NUMBER, r"$x^2\ge0$"),
    ("Let $x$ be a real number with $x>5$.", "$x$", NUMBER, r"$x^2\ge0$"),
    ("Let $n$ be an integer.", "$n$", NATURAL, r"$n^2\ge0$"),
    ("Let $a$ and $b$ be integers.", "$a$ and $b$", [*NATURAL, "coprime", "relatively prime", "distinct", "both odd"], r"$(a+b)^2\ge0$"),
    (r"Let $A$ be a real $n\times n$ matrix.", "$A$", MATRIX, r"$\det(A)^2\ge0$"),
    ("Let $X$ be a topological space.", "$X$", TOPOLOGY, "every closed subset of $X$ is closed"),
    ("Let $X$ be a metric space.", "$X$", METRIC, "every closed subset of $X$ is closed"),
    ("Let $G$ be a group.", "$G$", GROUPS, r"$xy=yx$ for all $x,y\in G$"),
    ("Let $R$ be a ring.", "$R$", RINGS, r"$xy=yx$ for all $x,y\in R$"),
]

# a letter of the text, sentences of a theorem that introduce it, and sentences after them that use it
TWICE = [
    (
        "Let $x$ be a real number with $x>2$.",
        ["There is a real number $x$ with $x^2=2$.", "We have $x^2\\ge0$ for every real number $x$.", "For every real number $x$ we have $x^2\\ge0$."],
        ["Moreover, $x^4\\ge0$.", "We have $x^4>1$.", "If $x>5$, then $x^4>5$.", "For every real number $y>x$ we have $y^3>x^3$."],
    ),
    (
        INTEGER,
        ["There is an integer $n$ with $n^2=9$.", "Every integer $n$ is a rational number.", "For every integer $n$ we have $n^2\\ge n$."],
        ["Moreover, $n^4\\ge0$.", "For all integers $m<n$ we have $m^3<n^3$.", "Every divisor of $n$ is at most $n$."],
    ),
    (
        r"Let $f\colon\mathbb{R}\to\mathbb{R}$ be a continuous function.",
        [r"There is a function $f\colon\mathbb{R}\to\mathbb{R}$ with $f(0)=1$.", r"Every differentiable function $f\colon\mathbb{R}\to\mathbb{R}$ is continuous."],
        ["Moreover, $f$ is measurable.", "We have $f(1)^2\\ge0$.", "If $f$ is bounded, then $f^2$ is bounded."],
    ),
]


# with a letter of the text these are read in other words that say the same: a range in front that the range at the end implies is said again, the index of a
# sequence is a real number where the text says so of its letter, a set is described by its elements and not by a definition, and `$f(x)=x^3$` is a function on the
# numbers that the text calls `$x$`
OTHERWISE = [
    r"Define $S$ to be the set of all integers $k$ with $k^2>10$. Then $4\in S$.",
    r"Let $S$ be the set of all integers $k$ with $k^2>10$. Then $4\in S$.",
    r"We define $S$ as the set of all integers $k$ with $k^2>10$. Then $4\in S$.",
    r"Let $S$ be the set of all integers $n$ with $n^2<10$. Then $3\in S$.",
    r"Let $f(x)=x^3$. If $x$ and $y$ are real numbers with $x<y$, then $f(x)<f(y)$ and $f$ is continuous.",
    r"For $n\ge1$ we have $n^2\ge n$, and $n^2>n$ for all $n\ge2$.",
    r"We have $x^2>0$ for all $x>0$, and $x^3>1$ if $x>1$.",
    r"Let $a_0=1$ and $a_n=na_{n-1}$ for $n\ge1$. Then $a_n=n!$ for all $n\ge0$.",
    r"Let $c_n=n$ for $n\ge0$. Let $(a_n)$ be a sequence of real numbers. Suppose that $a_{k+1}=2a_k$ for all $k\ge0$. Then $a_1=2a_0$.",
    r"Let $(a_n)$ be a sequence of real numbers. Suppose that $a_n=0$ for all $n\ge5$ and $a_n\le n$ for all $n$ with $n^2\le9$. Then $a_1\le1$.",
    # (a letter whose kind the statement leaves to its name, and which the text introduces as a real number)
    r"Let $n\ge2$. For all $x>0$ we have $x+n>0$ if $n$ is even.",
    r"Let $n\ge2$. Let $x>0$. If $n$ is even, then $x+n>0$.",
    r"Let $m\ge1$. Then $m^2\ge m$.",
    r"Let $p$ be a prime and let $n\ge1$. Let $G$ be a group of order $p^n$. Then $G$ is finite.",
    r"Let $n$ be a positive integer and let $x_1,\dots,x_n$ be real numbers. Let $1\le j\le n$. Then $\sum_{1\le i<j}x_i\ge0$.",
    r"Let $n$ be a positive integer and let $x_1,\dots,x_n$ be real numbers. Let $1\le j\le n$. Then $\sum_{1\le k<j}x_k\ge0$.",
    r"Every integer $n>2$ satisfies $k+2\le2n$ for all $k<n$.",
    r"We have $2^n>n$ for all $n\ge0$. We have $2^n\le n^2$ for $2\le n\le4$.",
    r"We have $2^n>n$ for all $n\ge0$, and $2^n\le n^2$ for $2\le n\le4$.",
    r"We have $2^n\le n^2$ for $2\le n\le4$ and $2^n>n$ for all $n\ge0$.",
    r"Let $N$ be a positive integer. We have $2^n>n$ for all $n\ge0$. We have $n^2\le N^2$ for $1\le n\le N$.",
    # (the two numbers are bound in the other order)
    r"Let $f\colon\mathbb{R}\to\mathbb{R}$ be a function. Suppose that $f(x)\ne f(y)$ for all real numbers $x\ne y$. Then $f$ is injective.",
    r"Let $f\colon\mathbb{R}\to\mathbb{R}$ be a function. Suppose that $f(x)\ne f(y)$ for all real numbers $x\ne y$. Then $f(1)\ne f(2)$.",
    # (`k` beside a real number, and beside an integer)
    *(KINDS := [
        r"Suppose that $k>0$ and $x<k$. Then $\frac xk<1$.",
        r"Suppose that $k\ne0$ and $x<k$. Then $\frac xk\ne1$.",
        r"If $x>0$ and $k>0$, then $kx>0$.",
        r"If $k>0$ and $k<x$, then $x>0$.",
        r"Suppose that \[ k>0\text{ and }x<k. \] Then $\frac xk<1$.",
        r"Suppose that \[ k\ne0\quad\text{and}\quad x<k. \] Then $\frac xk\ne1$.",
    ]),
]

# `n\\in\\mathbb{Z}` as one of several conditions
WHOLE = re.compile(r"(?<![A-Za-z\\])[a-z]\\in \\mathbb\{Z\}\\land ")


def indexed(a, b):
    """Whether two reports about definitions differ only in the numbers over which an index ranges: after `Let $n$ be a real number.` in the text,
    `Let $a_n=\\frac1n$ for $n\\ge1$.` defines `$a_n$` for all real numbers from 1 on."""
    real = lambda s: re.sub(r"\\mathbb\{[NZ]\}", r"\\mathbb{R}", WHOLE.sub("", s))
    values = lambda r: [dict(d, reading=re.sub(r"[()]", "", real(d.get("reading", "")))) for d in r["definitions"]]
    return a["definitions"] != b["definitions"] and same(*(dict(r, claims=[*map(real, r["claims"])], definitions=values(r)) for r in (a, b)))


def same(a, b):
    """Whether two reports say the same, without the variables in front that a claim does not name."""
    less = [dict(r, claims=[needed(c) for c in r["claims"]]) for r in (a, b)]
    return pairs.same(a, b) or pairs.same(*less)


def after(says, theorem):
    vocab = re.match(r"%vocab \S+\n|", theorem).group()
    return vocab + says + "\n\n\\begin{theorem}\n" + theorem[len(vocab) :] + "\n\\end{theorem}"


def inside(says, theorem):
    vocab = re.match(r"%vocab \S+\n|", theorem).group()
    return vocab + says + " " + theorem[len(vocab) :]


def said(report):
    return [w for _, w in report["why"]] + report["claims"]


def results(report):
    """The report without the unread sentences of the text."""
    why = [(s, w) for s, w in report["why"] if "wibble" not in s]
    return dict(report, read=not why, why=why)


def one_letter(read, part):
    alone, others = pairs.alone(read, [t for t in words.statements()[part] if "\\begin{" not in t])
    yield from others
    for what, (says, never) in context.SAYS.items():
        # (the order of the variables of a symbol with two of them is that in which they are bound)
        cases = [
            (t, r, says.replace("X", x), ANEW.replace("X", x))
            for t, r in alone
            if not any(str(d).count("mapsto") > 1 for d in r["definitions"])
            for x in context.letters(t)
            if x != never
        ]
        text, theorem = read([after(s, t) for t, _, s, _ in cases]), read([inside(s, t) for t, _, s, _ in cases])
        uses = []
        for case, a, b in zip(cases, text, theorem):
            t, r, s, _ = case
            if not a["read"]:
                yield "unread", t, []
            elif same(a, r):
                yield "right", t, []
            elif b["read"] and same(a, b):
                uses.append((case, a))
                yield "right", t, []
            elif t in OTHERWISE or what == "a number" and indexed(a, r):
                yield "skipped", t, []
            else:
                yield "wrong", s + " | " + t, [f"after the text has introduced its letter as {what}:", *a["claims"], "alone:", *r["claims"], "in the theorem:", *said(b)]
        ended = map(results, read([after(s + " " + new, t) for (t, _, s, new), _ in uses]))
        for ((t, r, s, new), before), a in zip(uses, ended):
            if not a["read"]:
                yield "unread", t, []
            elif same(a, r) or not same(a, before):
                yield "right", t, []
            else:
                yield "wrong", s + " " + new + " | " + t, ["after an unread sentence that introduces the letter anew:", *a["claims"], "alone:", *r["claims"]]


def compared(read, cases):
    """(a text, its plain form, the words before both): the readings of the two."""
    got = read([a for a, _, _ in cases] + [b for _, b, _ in cases])
    for (a, _, what), x, y in zip(cases, got, got[len(cases) :]):
        if x["read"] and y["read"] and same(x, y):
            yield "right", a, []
        elif not x["read"]:
            yield "unread", a, []
        else:
            yield "wrong", a, [*said(x), what, *said(y)]


# an object without a letter
NAMELESS = re.compile(
    r"\b([Aa]n?|[Aa]ny|[Ee]very|[Ee]ach|[Nn]o|[Tt]wo|[Ss]ome|[Tt]he|between) ([a-z-]+ )*(integer|number|set|subset|group|subgroup|ring|field|space|"
    r"function|sequence|matrix|divisor|prime|element|operator|root|zero|multiple|square|sum|product|interval)s?\b(?! ([a-z]+ )?\$)"
)
# statements about an object that is described with the help of one without a letter
DESCRIBED = [
    "%vocab structures\nLet $H$ be a subgroup of a cyclic group. Then $H$ is cyclic.",
    "%vocab structures\nLet $H$ be a subgroup of a finite group. Then $H$ is finite.",
    "%vocab structures\nLet $T$ be a linear operator between normed spaces. Then $T$ is continuous if and only if $T$ is bounded.",
    "%vocab structures\nLet $U$ and $W$ be finite-dimensional subspaces of a vector space. Then $U+W$ is finite-dimensional.",
    "%vocab types\nLet $H$ be a subgroup of a finite group. Then $H$ is finite.",
    "%vocab types\nLet $V$ be a vector space, and let $U$ and $W$ be subspaces of $V$. Then $U\\cap W$ is a subspace of $V$.",
    "Suppose that a real number $x$ satisfies $x>1$. If an integer is even, then its square is even. Then $x^2>1$.",
    "The square of an odd integer is odd. Let $m$ be an integer. Then $m^2\\ge0$.",
]


def written(text):
    """The letters of the formulas of `text`."""
    return set("".join(re.sub(r"\\[A-Za-z]+", " ", f) for f in re.findall(r"\$[^$]*\$|\\\[.*?\\\]", text, re.S)))


def unwritten(read, part):
    alone, others = pairs.alone(read, [t for t in [*DESCRIBED, *words.statements()][part] if "\\begin{" not in t])
    yield from others
    also = lambda x: f" Moreover, ${x}={x}$."
    # (`e`, `i`: letters with a meaning of their own)
    known = {x for x, r in zip(string.ascii_letters, read(["$1=1$." + also(x) for x in string.ascii_letters])) if r["read"]}
    free = [[x for x in string.ascii_letters if x not in known and x not in written(t)] for t, _ in alone]
    for (t, r), xs, a in zip(alone, free, read([t + "".join(map(also, xs)) for (t, _), xs in zip(alone, free)])):
        left = [w.strip() for w, _ in a["why"]]
        read_ones = [x for x in xs if also(x).strip() not in left]
        if not read_ones and a["claims"] == r["claims"]:
            yield "right", t, []
        elif not read_ones and len(left) > len(xs):
            # (a sentence of the statement is not read any more: `Let $k>0$.` beside an `$m$`)
            yield "unread", t, []
        elif not read_ones and t in KINDS:
            yield "skipped", t, []
        else:
            yield "wrong", t, [f"letters that the statement does not write are read after it: {read_ones}", *a["claims"], "alone:", *r["claims"]]
    cases = []
    for (t, r), xs in zip(alone, free):
        *first, last = sentences(t)
        if first and NAMELESS.search("".join(first)):
            cases += [(t, r, x, "".join(first).rstrip() + f" Let ${x}$ be a real number with ${x}>5$. " + last.lstrip()) for x in xs]
    for (t, r, x, new), a in zip(cases, read([c[3] for c in cases])):
        if not a["read"]:
            yield "unread", new, [w for _, w in a["why"]]
        elif same(a, r):
            yield "right", new, []
        elif not r["claims"]:
            # (a definition asks that there is such an object, which changes nothing)
            yield "skipped", new, []
        else:
            yield "wrong", new, [f"with ${x}$ introduced before the last sentence:", *a["claims"], "alone:", *r["claims"]]


def test(read, part=slice(None)):
    yield from one_letter(read, part)
    yield from unwritten(read, part)
    uses = [(after(says, t), inside(says, t), "with the sentence in the theorem:") for says, ts in USES.items() for t in ts]
    yield from compared(read, uses[part])
    lets = []
    for says, name, ws, claim in OBJECTS:
        verb = "are" if " and " in name else "is"
        for w in ws:
            new, plain = f"Let {name} be {w}. Then {claim}.", f"Suppose that {name} {verb} {w}. Then {claim}."
            lets += [(place(says, new), place(says, plain), "with `Suppose that`:") for place in (after, inside)]
    yield from compared(read, lets[part])
    twice = [(after(says, f"{a} {b}"), f"{a} {b}", "without the text:") for says, first, second in TWICE for a in first for b in second]
    yield from compared(read, twice[part])
