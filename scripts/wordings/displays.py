"""Words in a display, next to statements in the line.

Every group of neighbours in a sentence of three or four statements (the sentences of the test `groupings`) stands in one display, with the words
between them. The layout does not change what the sentence says. It can only help: where the words of the line leave two groupings open, the display
shows which statements belong together (`$A$ and \\[B\\quad\\text{if }C.\\]`). Where the line has one meaning and the display groups the statements in
another way (`$A$ if and only if \\[B\\quad\\text{if }C.\\]`), the reader has two, and the sentence has to be refused."""

import itertools

from .connectives import ATOMS, CTX, judge, place
from .groupings import JOINTS, Open, Unsure, expected, meaning, sentence


def displayed(names, js, i, j):
    """The sentence with the statements from number i to number j in one display."""
    out = ""
    for k, n in enumerate(names):
        formula = ATOMS[n][0]
        out += r"\[ " + formula[1:-1] if k == i else formula[1:-1] if i < k <= j else formula
        if k == len(js):
            return out + (r" \]" if j == k else "")
        text, _, comma = js[k]
        words = text.lstrip(",").strip()
        if i <= k < j:
            out += ("," if comma else "") + r"\quad\text{" + words + (" }" if words == "if" else r"}\quad ")
        else:
            out += ("," if comma else "") + (r" \]" if k == j else "") + " " + words + " "
    return out


def inside(text):
    """The point or the comma behind a display, in it."""
    return text.replace(r" \],", r", \]").replace(r" \].", r". \]")


def same(a, b):
    """Whether two meanings agree for all truth values of the statements."""
    values = [dict(zip("ABCDE", v)) for v in itertools.product((False, True), repeat=5)]
    f, g = (eval("lambda A, B, C, D, E: " + m, {"__builtins__": {"bool": bool}}) for m in (a, b))
    return all(bool(f(**v)) == bool(g(**v)) for v in values)


def meanings(pos, names, js, i, j):
    """The meanings of the sentence: none, if it has to be refused."""
    drawn = any(o == "so" for _, o, _ in js[i:j])
    if drawn and pos == "claim" and (i > 0 and js[i - 1][1] in ("if", "iff") or j < len(js) and js[j][1] == "iff"):
        # `$A$ if \[B\quad\text{and hence}\quad C\]`: the display puts a consequence into the condition
        return []
    try:
        line = expected(pos, names, js, None)
    except Open:
        line = []
    try:
        if drawn and pos != "claim":
            raise Open
        one = meaning(names[i : j + 1], js[i:j], None)
        group = expected(pos, names[:i] + [one] + names[j + 1 :], js[:i] + js[j:], None)
    except Open:
        group = []
    if line and group and not any(same(a, b) for a in line for b in group):
        return []
    return line or group


def sentences():
    """(the pattern of the sentence, the theorem, its meanings; none: it has to be refused)"""
    seen = set()
    for n in (3, 4):
        names = list("ABCD"[:n])
        for js in map(list, itertools.product(JOINTS, repeat=n - 1)):
            for pos in ("claim", "suppose", "if"):
                if pos == "if" and any(o in ("if", "iff") for _, o, _ in js):
                    continue
                for i, j in itertools.combinations(range(n), 2):
                    try:
                        ms = meanings(pos, names, js, i, j)
                    except Unsure:
                        continue
                    text = inside(place(pos, displayed(names, js, i, j)))
                    if text not in seen:
                        seen.add(text)
                        yield sentence(names, js, None), text, ms


def test(read, every=1):
    cases = list(sentences())[::every]
    for (pat, text, ms), r in zip(cases, read([c[1] for c in cases])):
        yield (judge(pat, ms, r["claims"]) if r["read"] else "unread"), text[len(CTX) :], r["claims"]
