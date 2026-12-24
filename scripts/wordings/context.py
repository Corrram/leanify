"""The running text before a statement does not change its reading.

Each statement stands after a sentence that Leanify does not read and that names every letter. A letter that the statement introduces is
its own letter then too, and the reading is the same. A letter that it uses without introducing it may be what the unread sentence
says, and the sentence that uses it is refused (`unread`)."""

import re

from . import pairs, words

GREEK = "alpha beta gamma delta varepsilon eta theta kappa lambda mu nu xi rho sigma tau varphi psi omega".split()
# (`d` and `e` have a meaning of their own in formulas)
LETTERS = [*"abcfghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ", *("\\" + g for g in GREEK)]
BEFORE = "Let " + ", ".join(f"${x}$" for x in LETTERS) + " be the wibbles of the grok."


def after(text):
    """The article whose running text is the unread sentence, with the statement after it."""
    vocab = re.match(r"%vocab \S+\n|", text).group()
    text = text[len(vocab) :]
    body = text if "\\begin{" in text else "\\begin{theorem}\n" + text + "\n\\end{theorem}"
    return vocab + BEFORE + "\n\n" + body


def test(read, every=1):
    texts = words.statements()[::every]
    alone = [(t, r) for t, r in zip(texts, read(texts)) if r["read"]]
    for (t, r), s in zip(alone, read([after(t) for t, _ in alone])):
        if [sentence for sentence, _ in s["why"] if "wibbles" not in sentence]:
            yield "unread", t, []
        elif pairs.same(r, s):
            yield "right", t, []
        else:
            yield "wrong", t, ["after the unread sentence:", *s["claims"], "alone:", *r["claims"]]
