"""What stands before a statement does not change its reading.

Each statement stands after a sentence that Leanify does not read and that names every letter. A letter that the statement introduces is
its own letter then too, and the reading is the same. A letter that it uses without introducing it may be what the unread sentence
says, and the sentence that uses it is refused (`unread`).

Each statement also stands after a theorem that defines every letter of it (`EARLIER`), and after a theorem or a section that introduces
every letter of it (`SAYS`). What a theorem says of its letters belongs to that theorem, and what a section says to that section: the
statement is read as if it stood alone. (Some sentences with several statements are refused there, `REFUSED`. After a section any statement may be refused, `unread`, where a sentence is read with a view to the whole running text: `Let $k>0$.` means a
real constant if the text has no index `$i$` or `$n$`.) And it stands after definitions of the article whose names are its letters with an index (`NAMED`): `x_0` has a
value then, and `every $x\\in A$` still introduces an `x`."""

import re

from . import pairs, words
from .readings import top

GREEK = "alpha beta gamma delta varepsilon eta theta kappa lambda mu nu xi rho sigma tau varphi psi omega".split()
# (`d` and `e` have a meaning of their own in formulas)
LETTERS = [*"abcfghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ", *("\\" + g for g in GREEK)]
BEFORE = "Let " + ", ".join(f"${x}$" for x in LETTERS) + " be the wibbles of the grok."
# what an earlier theorem says of the letter X: the sentence, the number of its definitions, and the letter that it cannot be said of
EARLIER = {
    "a number": ("Let $X=1$.", 1, ""),
    "numbers with an index": ("Let $X_1=1$ and $X_2=1$.", 2, ""),
    "a set": (r"Let $X=\{1,2\}$.", 1, ""),
    "a function": ("Let $X(t)=t+1$ for every real number $t$.", 1, "t"),
    "a sequence": (r"Define $X_t=t+1$ for $t\ge1$.", 1, "t"),
    "a recursion": (r"Define $(X_n)$ by $X_1=1$ and $X_{n+1}=2X_n$ for $n\ge1$.", 2, "n"),
}

# what the text says of the letter X, and the letter of which it cannot say it
SAYS = {
    "a number": ("Let $X$ be a real number with $X>2$.", ""),
    "an integer": ("Let $X$ be an integer.", ""),
    "a set": ("Let $X$ be a set of real numbers.", ""),
    "a function": (r"Let $X\colon\mathbb{R}\to\mathbb{R}$ be a function.", ""),
    "a sequence": ("Let $(X_n)$ be a sequence of real numbers.", "n"),
}
# a definition of the article with the letter X in its name
NAMED = "Set $X_0\\coloneqq5$."
# statements that say the same in another form after the unread sentence: their claims, and the values of their definitions
OTHERWISE = {
    # (the only number of that sort is a definition of `m`)
    r"Suppose that $m$ is the only multiple of $3$ such that $10<m<13$. Then $m=12$.": (
        ["m=12"],
        [
            r"\iota x\in \mathbb{R}.\ (x\in \mathbb{Z}\land 3\in \mathbb{Z}\land (\exists s\in \mathbb{R},\ s\in \mathbb{Z}\land x=3\,s))\land 10<x\land x<13"
        ],
    ),
    # (an element of the set is an integer, whatever its letter)
    r"Suppose that $m\in\{1,2,3\}$ and $m>1$. Then $m\ge2$.": (
        [r"\forall x\in \mathbb{R}\text{ with }(x=1\lor x=2)\lor x=3,\ 1<x\Rightarrow 2\le x"],
        [],
    ),
    # (the first definition is said again)
    r"Let $a=2$. Let $b=a+1$. \begin{lemma}We have $b=3$.\end{lemma}": (["b=3"], ["2", "2", "a+1"]),
}
# (the only element is a definition of `k`)
OTHERWISE |= {
    rf"Suppose that ${k}$ is the only element of $[1,9]$ such that ${k}^2=4$. Then ${k}=2$.": (
        [f"{k}=2"],
        [r"\iota x\in \mathbb{R}.\ (1\le x\land x\le 9)\land {x}^{2}=4"],
    )
    for k in ("k", "k_0")
}
# (the two numbers in the other order)
OTHERWISE |= {
    rf"Let $f\colon\mathbb{{R}}\to\mathbb{{R}}$ be a function such that $f({x})\le f({y})$ whenever ${x}\le {y}$. Then $f(x)\le f(x+1)$ for all $x$.": (
        [
            r"\forall x\in \mathbb{R}\to \mathbb{R}\text{ with }(\forall y\in \mathbb{R},\ \forall z\in \mathbb{R}\text{ with }z\le y,\ x(z)\le x(y)),"
            r"\ \forall y\in \mathbb{R},\ x(y)\le x(y+1)"
        ],
        [],
    )
    for x, y in ("xy", "st")
}
# statements that have another meaning after the unread sentence, a known gap (docs/writing.md): the sentence says something of `x`, another theorem gives `x` a
# value, and `if $x<5$` uses it without introducing it
KNOWN = {
    r"\begin{theorem}Let $x=1$.\end{theorem} \begin{theorem}Then " + s + r"\end{theorem}"
    for s in (
        "the following hold: (i) for every $x>1$ we have $x^2>1$; (ii) if $x<5$, then $x<6$.",
        "(a) for every $x>1$ we have $x^2>1$, and (b) if $x<5$, then $x<6$.",
    )
}
# why a sentence with several statements is refused after a theorem that gives its letters a value, a known gap too: a part of the sentence is also read on its
# own, and the letter has the value of the theorem there, `there is a real number $t$ such that $t>x$, and $t>0$`
REFUSED = (
    "is not defined outside the phrase that introduces it",
    "say something else in sentences of their own",
    "inside this sentence than in a sentence of their own",
    "is a condition on",
    "do not say that the numbers behind them lie in it",
)
# the name of a definition in a reading, and the notations of the vocabulary that give way to a definition with their letter: the `p_n` of the primes
NAME = re.compile(r"\\operatorname\{([A-Za-z0-9.]+)\}")
NOTATIONS = {"Arithmetic.nthPrime": r"p_{\cdot}"}
# a range that the reading gives as a condition, `x\in\mathbb{R}` with `A(x)`, and one that it gives as a set, `x\in A`
CONDITION = re.compile(r"(\\forall|\\exists) (\w)\\in \\mathbb\{R\}\\text\{ with \}([^\s(),]+)\(\2\)")


# a letter with a number or a prime, `x_1`, `x_{12}`, `x'`
MARKED = re.compile(r"(?:\\[a-zA-Z]+|[a-zA-Z])(?:_(?:\d|\{\d+\})|'+)")


def after(text, before):
    """The article in which the statement stands after `before`."""
    vocab = re.match(r"%vocab \S+\n|", text).group()
    text = text[len(vocab) :]
    body = text if "\\begin{" in text else "\\begin{theorem}\n" + text + "\n\\end{theorem}"
    return vocab + before + "\n\n" + body


def letters(text):
    """The letters in the formulas of a text."""
    formulas = " ".join(re.findall(r"\$([^$]*)\$", text))
    formulas = re.sub(r"\\(mathbb|mathrm|operatorname|mathcal|text)\{[^}]*\}", " ", formulas)
    commands = re.findall(r"\\[a-zA-Z]+", formulas)
    plain = re.sub(r"\\[a-zA-Z]+", " ", formulas)
    return [x for x in LETTERS if x in (commands if len(x) > 1 else plain)]


def theorem(text, says, never):
    """A theorem that defines the letters of the text, and their number. Not a letter that the text has with a number or a prime alone: `$A_1$` is another letter
    than the `$A$` of the theorem, and some forms with it are refused then, `Let $A_1,A_2\\subseteq\\mathbb{R}$.` behind `Let $A=\\{1,2\\}$.`"""
    plain = letters(MARKED.sub(" ", text))
    known = [x for x in letters(text) if x != never and (x in plain or "X_1" in says)]
    return "\\begin{theorem}\n" + " ".join(says.replace("X", x) for x in known) + "\n\\end{theorem}", len(known)


def section(text, says, never):
    """A section that introduces the letters of the text, the head of the next section, and the number of the letters."""
    known = [x for x in letters(text) if x != never]
    said = " ".join(says.replace("X", x) for x in known)
    return "\\section{First}\n\n" + said + "\n\n\\section{Second}", len(known)


def definitions(text, says, never):
    """Definitions of the article with the letters of the text in their names, and their number. Not of a letter that has an index in the text."""
    known = [x for x in letters(text) if x + "_" not in text]
    return "\\begin{definition}\n" + " ".join(says.replace("X", x) for x in known) + "\n\\end{definition}", len(known)


def by_symbol(s, symbols):
    """A reading in which the definitions have their symbols, also where an earlier definition has the same one and the reading gives their names:
    `S(2)` for `\\operatorname{S1}(2)`, and `a_{2}(x)` for `\\operatorname{a}(2,x)`."""
    out, i = "", 0
    while m := NAME.search(s, i):
        symbol = symbols.get(m.group(1), m.group())
        out += s[i : m.start()]
        i, args = m.end(), []
        if "\\cdot" in symbol and s[i : i + 1] == "(":
            depth, k = 0, i
            while True:
                depth += (s[k] in "([{") - (s[k] in ")]}")
                k += 1
                if not depth:
                    break
            args = [by_symbol(a, symbols) for a in top(s[i + 1 : k - 1], ",")]
            i = k
        while args and "\\cdot" in symbol:
            symbol = symbol.replace("\\cdot", args.pop(0), 1)
        out += symbol + ("(" + ",".join(args) + ")" if args else "")
    return out + s[i:]


def without(report, k):
    """A report without its first `k` definitions, and without the names and numbers of the others: a word that the text defines, whose symbol is its name (`small3`),
    is counted among the words of the statement."""
    symbols, count = dict(NOTATIONS), {}
    for i, d in enumerate(report["definitions"]):
        symbols[d["name"]] = "\\operatorname{earlier}" if i < k else d["symbol"]
        if i >= k and d["symbol"] == f"\\operatorname{{{d['name']}}}":
            word = d["name"].rstrip("0123456789")
            count[word] = count.get(word, 0) + 1
            symbols[d["name"]] = f"\\operatorname{{{word}}}^{{{count[word]}}}"
    said = lambda text: CONDITION.sub(r"\1 \2\\in \3", by_symbol(text, symbols))
    named = [{key: said(v) for key, v in d.items() if key not in ("name", "index")} for d in report["definitions"][k:]]
    return dict(report, claims=[said(c) for c in report["claims"]], definitions=sorted(named, key=str))


def exchanged(claim):
    """A claim with two neighbouring indices in the other order, `$a_i=a_m$ for some $i\\ne m$`: there are `m` and `i` as there are `i` and `m`."""
    m = re.search(r"\\exists (\w)\\in \\mathbb\{R\},\\ \1\\in \\mathbb\{N\}\\land \(\\exists (\w)\\in \\mathbb\{R\},\\ \(\2\\in \\mathbb\{N\}\\land ", claim)
    if not m:
        return claim
    other = {m[1]: m[2], m[2]: m[1]}
    return claim[: m.end()] + re.sub(r"(?<![A-Za-z\\])[A-Za-z](?![A-Za-z])", lambda x: other.get(x[0], x[0]), claim[m.end() :])


def continued(report):
    """Whether a symbol of the text gets a further formula, `$\\kappa_b=\\frac1b$` for `$b\\in(0,\\frac12)$` beside `$\\kappa_w=w$` for `$w\\in[\\frac12,1)$`.
    After a sentence that names `$\\kappa$` and `$b$` this is a symbol of its own, with the same values."""
    symbols = [d["symbol"] for d in report["definitions"]]
    return len(set(symbols)) < len(symbols)


def otherwise(text, report):
    """Whether a report says the same in the form that `OTHERWISE` has for the text."""
    return (report["claims"], [d.get("reading") for d in report["definitions"]]) == OTHERWISE.get(" ".join(text.split()))


def test(read, part=slice(None)):
    alone, others = pairs.alone(read, words.statements()[part])
    yield from others
    for (t, r), s in zip(alone, read([after(t, BEFORE) for t, _ in alone])):
        if [sentence for sentence, _ in s["why"] if "wibbles" not in sentence]:
            yield "unread", t, []
        elif pairs.same(r, s) or pairs.same(r, dict(s, claims=[exchanged(c) for c in s["claims"]])):
            yield "right", t, []
        elif otherwise(t, s):
            yield "right", t, []
        elif " ".join(t.split()) in KNOWN:
            yield "known", t, []
        elif continued(r):
            yield "skipped", t, []
        else:
            yield "wrong", t, ["after the unread sentence:", *s["claims"], "alone:", *r["claims"]]
    earlier = [("theorem", theorem, what, *e) for what, e in EARLIER.items()]
    earlier += [(name, place, what, says, 0, never) for what, (says, never) in SAYS.items() for name, place in (("theorem", theorem), ("section", section))]
    earlier.append(("definition", definitions, "names with an index", NAMED, 1, ""))
    for name, place, what, says, count, never in earlier:
        before = [place(t, says, never) for t, _ in alone]
        cases = [(t, r, b, k) for (t, r), (b, k) in zip(alone, before) if k]
        for (t, r, _, k), s in zip(cases, read([after(t, b) for t, _, b, _ in cases])):
            if s["read"] and (pairs.same(without(r, 0), without(s, k * count)) or otherwise(t, without(s, k * count))):
                yield "right", t, []
            elif s["read"] and t.startswith(("As usual, ", "Recall that ")):
                # (a definition that the vocabulary has: the claims name it, or say what it says)
                yield "skipped", t, []
            elif not s["read"] and any("has a meaning of its own in this article" in w for _, w in s["why"]):
                # (a word that the article defines for functions, beside a symbol for a function: it asks for other words)
                yield "unread", t, []
            elif not s["read"] and any(p in w for _, w in s["why"] for p in REFUSED):
                yield "unread", t, []
            else:
                said = [w for _, w in s["why"]]
                info = [f"after a {name} in which its letters are {what}:", *said, *s["claims"], "alone:", *r["claims"]]
                yield "wrong" if s["read"] else "unread" if name == "section" else "not here", t, info
