"""The layout of a text does not change its reading.

Each statement is written in other layouts: a formula as a display in every environment, with its punctuation inside or behind it, the words at
the end of a sentence in the display with their formulas, other line breaks and paragraphs, comments, ties, spaces in formulas, other
commands for the same signs. The reading has to stay the same, or the sentence is not read. The test `displays` has the sentences with some of
their statements in one display."""

import re

from . import pairs
from .readings import needed

RELATION = r"=|\\le|\\ge|<|>|\\in|\\mid|\\ne"
FORMULA = r"(?<!\\)\$([^$]+)\$"
# the words before a statement, and those before or behind a formula that is no statement of its own
BEFORE = r"(Then|have|holds that|that|if|If|whenever|when|then|satisfies|satisfy|Hence|So|Thus|get|and|with|iff|only if|because|since|as|obtain|gives|,)\s*$"
RANGE = r"(all|every|each|any|for|some|no|let|Let|Fix)\s*$"
BEHIND = r"\s*(is|are|be|has|have|in|of|on|holds|hold)\b"


def parts(text):
    """(is it a formula, the part) for the parts of a text."""
    out, i = [], 0
    for m in re.finditer(r"(?<!\\)\$[^$]+\$|\\\[.*?\\\]|\\begin\{(equation|align)\*?\}.*?\\end\{\1\*?\}", text, re.S):
        out += [(False, text[i : m.start()]), (True, m.group(0))]
        i = m.end()
    return [*out, (False, text[i:])]


def words(f):
    """The layout that changes the words between the formulas."""
    return lambda text: ["".join(x if formula else f(x) for formula, x in parts(text))]


def formulas(f):
    """The layout that changes the formulas in the line."""
    return lambda text: ["".join(f(x) if formula and x.startswith("$") else x for formula, x in parts(text))]


def display(start, end, inside=True):
    """Each statement that is a formula as a display."""

    def go(text):
        for m in re.finditer(FORMULA + r"([,.;])?", text):
            body, point, before, behind = m.group(1), m.group(2) or "", text[: m.start()], text[m.end() :]
            if not re.search(RELATION, body) or not re.search(BEFORE, before) or re.search(RANGE, before):
                continue
            if point or not re.match(BEHIND, behind):
                yield before + start + body + (point if inside else "") + end + ("" if inside else point) + behind

    return go


def tail(start, end, style):
    """The last statement of a sentence in one display with the words and formulas behind it."""

    def go(text):
        for m in re.finditer(FORMULA, text):
            before, behind = text[: m.start()], text[m.end() :]
            stop = re.search(r"\.(\s|$)", behind)
            if not stop or not re.search(RELATION, m.group(1)) or not re.search(BEFORE, before) or re.search(RANGE, before) or re.match(BEHIND, behind):
                continue
            rest, behind = behind[: stop.start()], behind[stop.start() + 1 :]
            if "$" not in rest or "\\" in re.sub(r"\$[^$]+\$", "", rest):
                continue
            if style == "one text" and not re.search(r"[a-z]", re.sub(r"\$[^$]+\$", "", rest)):
                continue
            body = m.group(1) + ("," if rest.startswith(",") else "")
            rest = rest.lstrip(",")
            if style == "one text":
                body += r" \quad\text{" + rest.strip() + "}"
            else:
                for k, x in enumerate(re.split(FORMULA, rest)):
                    if k % 2:
                        body += x
                    elif x.strip():
                        body += r"\quad\text{" + x.lstrip() + "}" if k == 0 and style == "quad" else r"\text{" + x + "}"
            if style == "columns":
                body = re.sub(r"(=|<|>|\\le(?![a-z])|\\ge(?![a-z]))", r"&\1", body, count=1).replace(r"\text", r"&& \text", 1)
            yield before + start + body + "." + end + behind

    return go


def commands(*pairs):
    """The layout with other commands for the same signs."""

    def go(x):
        for a, b in pairs:
            x = re.sub(re.escape(a) + r"(?![a-zA-Z])", lambda _, b=b: b, x)
        return x

    return formulas(go)


SIGN = r"(=|<|>|\\le(?![a-z])|\\ge(?![a-z]))"
LAYOUTS = {
    r"\[ \]": display(r"\[ ", r" \]"),
    r"\[ \] and the point behind it": display(r"\[ ", r" \]", False),
    "$$ $$": display("$$", "$$"),
    "equation": display("\\begin{equation}\\label{eq:q}\n", "\n\\end{equation}"),
    "equation*": display("\\begin{equation*}\n", "\n\\end{equation*}"),
    "align*": display("\\begin{align*}\n", "\n\\end{align*}"),
    "gather*": display("\\begin{gather*}\n", "\n\\end{gather*}"),
    "words in a display": tail(r"\[ ", r" \]", "words"),
    "words behind a quad": tail(r"\[ ", r" \]", "quad"),
    "words with their formulas": tail(r"\[ ", r" \]", "one text"),
    "words in align*": tail("\\begin{align*}\n", "\n\\end{align*}", "columns"),
    "a line for each word": words(lambda x: x.replace(" ", "\n")),
    "a comment": words(lambda x: x.replace(" ", " % a comment $x$\n", 1)),
    "ties": words(lambda x: re.sub(r" $", "~", x)),
    "two spaces": words(lambda x: x.replace(" ", "  ")),
    "a paragraph": lambda t: [t.replace(". Then", ".\n\nThen")],
    r"\( \)": formulas(lambda x: r"\(" + x[1:-1] + r"\)"),
    "the point in the formula": lambda t: [re.sub(r"\$([,.])(?=\s|$)", r"\1$", t)],
    "thin spaces": formulas(lambda x: re.sub(SIGN, r"\\,\1\\,", x)),
    r"\leq": commands((r"\le", r"\leq"), (r"\ge", r"\geq"), (r"\ne", r"\neq")),
    r"\leqslant": commands((r"\le", r"\leqslant"), (r"\ge", r"\geqslant")),
    r"\left \right": formulas(lambda x: x if re.search(r"\\left|\\big|\\Big|\\\{|\[|\]", x) else x.replace("(", r"\left(").replace(")", r"\right)")),
}


def theorem(text, new):
    """The new layout as a body of its own, where its display would be taken for an environment of the article."""
    return new if "\\begin{" in text or "\\begin{" not in new else "\\begin{theorem}\n" + new + "\n\\end{theorem}"


def accents(report):
    """A report in which a definition with an accent is the operation: `\\bar x` may be `bar` said of `x`, or the name `\\bar{x}`."""
    said = lambda text: re.sub(r"\\(bar|hat|tilde)\{\w\}(?=\(|$)", r"\1", text)
    return dict(
        report, claims=[said(c) for c in report["claims"]], definitions=[dict(d, name=said(d["symbol"]), symbol=said(d["symbol"])) for d in report["definitions"]]
    )


def statements(claim):
    """The claims `A` and `B` of a claim `A \\land B`: a display of two statements is one claim, and the line has one for each."""
    depth, start, cuts = 0, 0, []
    for m in re.finditer(r"\\left|\\right|[({\[]|[)}\]]|,\\ |\\land\b|\\lor\b|\\Rightarrow\b|\\Leftrightarrow\b|\\exists\b", claim):
        t = m.group()
        if t in "({[":
            depth += 1
        elif t in ")}]":
            depth -= 1
        elif depth == 0 and t == ",\\ ":
            start, cuts = m.end(), []
        elif depth == 0 and t == "\\land":
            cuts.append(m.span())
        elif depth == 0 and t in ("\\lor", "\\Rightarrow", "\\Leftrightarrow", "\\exists"):
            return [claim]
    ends = [a for a, _ in cuts] + [len(claim)]
    return [claim[:start] + claim[a:b].strip() for a, b in zip([start] + [b for _, b in cuts], ends)]


INDICES = re.compile(r"\(\\forall (\w)\\in \\mathbb\{R\}\\text\{ with \}\\neg \(\1\\in \\mathbb\{Z\}\\land \d\\le \1\),\\ \w\(\1\)=0\)")


def unindexed(claim):
    """A claim without the words that the terms of a sequence at other numbers than its indices are 0."""
    s = INDICES.sub("@", claim)
    return s.replace("@\\land ", "").replace("\\land @", "").replace("\\text{ with }@", "")


def same(a, b):
    """Whether two reports say the same. A claim may have a variable in front of it in one layout that it does not name, and one layout may leave
    out what a sequence is outside of its indices (`such that $x_0=1$ and $x_{n+1}=x_n$ for all $n\\ge0$`)."""
    less = [dict(accents(r), claims=[needed(c) for c in accents(r)["claims"]]) for r in (a, b)]
    split = [dict(r, claims=[needed(s) for c in r["claims"] for s in statements(c)]) for r in less]
    if pairs.same(a, b) or pairs.same(*less) or pairs.same(*split):
        return True
    bare = [dict(r, claims=[unindexed(c) for c in r["claims"]]) for r in (a, b)]
    return (a["claims"] == bare[0]["claims"]) != (b["claims"] == bare[1]["claims"]) and same(*bare)


def layouts(text):
    """(the name of a layout, the statement in it). A first line `%vocab FIELDS` stays the first line."""
    fields, body = re.match(r"(%vocab \S+\n)?(.*)", text, re.S).groups("")
    for name, layout in LAYOUTS.items():
        for new in layout(body):
            if new != body:
                yield name, fields + theorem(body, new)


def test(read, part=slice(None)):
    alone, others = pairs.alone(read, pairs.statements()[part])
    yield from others
    cases = [(r, name, v) for t, r in alone for name, v in layouts(t)]
    for (r, name, v), s in zip(cases, read([c[2] for c in cases])):
        if not s["read"]:
            yield "unread", v, []
        elif same(r, s):
            yield "right", v, []
        else:
            yield "wrong", v, [f"in the layout `{name}`:", *s["claims"], "before:", *r["claims"]]
