"""What stands before a statement does not change its reading.

Each statement stands after a sentence that Leanify does not read and that names every letter. A letter that the statement introduces is
its own letter then too, and the reading is the same. A letter that it uses without introducing it may be what the unread sentence
says, and the sentence that uses it is refused (`unread`).

Each statement also stands after a theorem that defines every letter of it (`EARLIER`). These definitions belong to that theorem: the
statement is read as if it stood alone."""

import re

from . import pairs, words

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
    """A theorem that defines the letters of the text, and their number."""
    known = [x for x in letters(text) if x != never]
    return "\\begin{theorem}\n" + " ".join(says.replace("X", x) for x in known) + "\n\\end{theorem}", len(known)


def without(report, k):
    """A report without its first `k` definitions, and without the names and numbers of the others."""
    named = [{key: v for key, v in d.items() if key not in ("name", "index")} for d in report["definitions"][k:]]
    return dict(report, definitions=named)


def test(read, every=1):
    texts = words.statements()[::every]
    alone = [(t, r) for t, r in zip(texts, read(texts)) if r["read"]]
    for (t, r), s in zip(alone, read([after(t, BEFORE) for t, _ in alone])):
        if [sentence for sentence, _ in s["why"] if "wibbles" not in sentence]:
            yield "unread", t, []
        elif pairs.same(r, s):
            yield "right", t, []
        else:
            yield "wrong", t, ["after the unread sentence:", *s["claims"], "alone:", *r["claims"]]
    for what, (says, count, never) in EARLIER.items():
        before = [theorem(t, says, never) for t, _ in alone]
        cases = [(t, r, b, k) for (t, r), (b, k) in zip(alone, before) if k]
        for (t, r, _, k), s in zip(cases, read([after(t, b) for t, _, b, _ in cases])):
            if s["read"] and pairs.same(without(r, 0), without(s, k * count)):
                yield "right", t, []
            else:
                said = [w for _, w in s["why"]]
                yield "wrong", t, [f"after a theorem in which its letters are {what}:", *said, *s["claims"], "alone:", *r["claims"]]
