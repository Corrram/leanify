"""The wordings of the documentation: each has the reading of its plain form.

A block of `tests/wordings.txt` is the text of one theorem, and after a line that begins with `= ` the text of another one. Every
sentence of both has to be read, and with the same claims and definitions, up to the names of bound letters, the order of the
variables in front and the order of conditions. After `~ ` stands a text that is read and says something else: the words by which the two differ count. After `! ` stands
a part of the finding: the wording is refused with it. A block that begins with an environment is the body of an article. Lines that
begin with `#` are headings, and after `#vocab FIELDS` the blocks are read with these fields."""

import os
import re

from .checker import ROOT
from .readings import equal

FILE = os.path.join(ROOT, "tests", "wordings.txt")


def blocks(path=FILE):
    """(line, text, sign, the plain form, the other text or the finding) of each block."""
    line, vocab = 1, ""
    with open(path, encoding="utf-8") as f:
        parts = re.split(r"(\n\s*\n)", f.read())
    for part in parts:
        rows = part.split("\n")
        for row in rows:
            if row.startswith("#vocab "):
                vocab = f"%vocab {row[7:].strip()}\n"
            elif row.startswith("#"):
                vocab = ""
        text = [r for r in rows if r.strip() and not r.startswith("#")]
        if text:
            first = line + next(i for i, r in enumerate(rows) if r.strip() and not r.startswith("#"))
            at = next((i for i, r in enumerate(text) if r[:2] in ("= ", "~ ", "! ")), None)
            if at is None:
                raise SystemExit(f"{path}:{first}: no plain form (`= …`), no other text (`~ …`) and no finding (`! …`)")
            rest = "\n".join([text[at][2:]] + text[at + 1 :])
            sign = text[at][0]
            yield first, vocab + "\n".join(text[:at]), sign, rest if sign == "!" else vocab + rest
        line += part.count("\n")


def same(a, b):
    """Whether two reports have the same claims and definitions."""
    if (a["claims"], a["definitions"]) == (b["claims"], b["definitions"]):
        return True
    if a["definitions"] != b["definitions"] or len(a["claims"]) != len(b["claims"]):
        return False
    return all(equal(c, d) for c, d in zip(a["claims"], b["claims"]))


def statements():
    """The statements that are read, for the tests that change them."""
    return list(dict.fromkeys(t for _, a, sign, b in blocks() if sign != "!" for t in (a, b)))


def alone(read, texts):
    """The statements that are read, each with its report, and the others as results of a test, which has nothing to compare for them."""
    reports = list(zip(texts, read(texts)))
    return [(t, r) for t, r in reports if r["read"]], [("skipped", t, []) for t, r in reports if not r["read"]]


def test(read, part=slice(None)):
    cases = list(blocks())[part]
    texts = list(dict.fromkeys(t for _, a, sign, b in cases for t in ((a,) if sign == "!" else (a, b))))
    res = dict(zip(texts, read(texts)))
    for line, a, sign, b in cases:
        A = res[a]
        text = f"tests/wordings.txt:{line}: {a}"
        if sign == "!":
            said = " ".join(w for _, w in A["why"])
            yield "right" if b in said and not A["read"] else "wrong", text, [said or "read", *A["claims"]]
            continue
        B = res[b]
        if A["read"] and B["read"] and same(A, B) == (sign == "="):
            yield "right", text, []
        else:
            both = [("the wording", A), ("the other text", B)]
            yield "wrong", text, [x for name, r in both for x in [name + ":", *(w for _, w in r["why"]), *r["claims"]]]
