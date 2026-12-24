"""Every word counts: in a statement that is read, a word or a formula is exchanged, and the reading has to change.

Each word is exchanged for one that no form knows, and for known words of its kind (`KINDS`), each formula for an unknown symbol. Then
the statement is not read, or it is read as something else. A word that can be exchanged without an effect was `ignored`, unless the
statement has the same reading without its whole sentence (a hypothesis that no claim uses), or docs/writing.md says that the word has
no effect there (`FREE`)."""

import os
import re

from . import pairs
from .checker import ROOT
from .hypotheses import sentences

TOKEN = re.compile(
    r"(\\cite(?:\[[^\]]*\])*\{[^{}]*\}|\$\$.*?\$\$|\$[^$]*\$|\\\[.*?\\\]|\\begin\{\w+\*?\}|\\end\{\w+\*?\}|\\[a-zA-Z]+\*?(?:\{[^{}$]*\})?|\\.|^%vocab \S+"
    r"|[A-Za-z]+|[^A-Za-z$\\]+)",
    re.S,
)
# a word, and words of its kind
KINDS = """
even: odd positive negative
odd: prime nonnegative
positive: nonzero negative
negative: positive
nonnegative: negative odd
nonzero: positive
prime: composite
rational: irrational
irrational: rational
continuous: bounded increasing
bounded: continuous open
differentiable: continuous
increasing: decreasing bounded
decreasing: increasing
constant: injective
convex: concave
concave: convex
injective: surjective
surjective: injective
bijective: injective
open: closed
closed: open
finite: infinite
infinite: finite
compact: open
nonempty: finite
empty: finite
countable: finite
every: some no
each: some
all: some
some: every
no: every
any: some
and: or
or: and
but: or
if: unless
unless: if
whenever: unless
iff: implies
greater: less
less: greater
least: most
most: least
larger: smaller
smaller: larger
both: either
either: both
neither: both
not: also
integer: prime
integers: primes
real: rational
two: three
three: two
distinct: equal
equal: distinct
coprime: equal
divides: equals
divisible: greater
minimum: maximum
maximum: minimum
supremum: infimum
infimum: supremum
converges: diverges
diverges: converges
convergent: bounded
group: ring
ring: group
subgroup: subset
union: intersection
intersection: union
first: last
last: first
"""
# parts without an effect: what stands before the part, the part, and what stands after it
FORMULA = r"\$[^$]*\$"
FREE = [
    # a letter that no phrase introduces is introduced where a formula uses it first
    (rf"\bLet ({FORMULA}(,|,? and) )*$|\b(sequence|integer|number) $", FORMULA, r""),
    # words that name the formula after them
    (r"\b[Tt]he ([a-z]+ )*$", r"[a-z]+", r"^( (?!(of|in|on|to|from|with|at|by|for|is|are|has|have)\b)[a-z]+)* \$"),
    # the name of an object that a formula defines, and what this name says of other objects
    (rf"\bdenote the ([a-z]+ )*{FORMULA} of ({FORMULA} and )?$", FORMULA, r""),
    (r"\bwe (call|refer to)\b[^.;]*$", r".*", r""),
    # a formula with `:=` in a sentence of prose defines its left side
    (r"\. $", r"We", r"^ set \\\[m:="),
    # `at least one of $a$ or $b$`, `at least one of $a$ and $b$`
    (rf"\bat least one of {FORMULA} $", r"and|or", r""),
]
KIND = {w: alternatives.split() for w, alternatives in (row.split(":") for row in KINDS.strip().splitlines())}


def like(word, model):
    return word.capitalize() if model[0].isupper() else word


def changed(text):
    """(the number of the exchanged part, the part, the statement with another one in its place)"""
    parts = TOKEN.findall(text)
    if "".join(parts) != text:
        return
    for i, part in enumerate(parts):
        if part.startswith(("$", "\\[")):
            yield i, part, "".join([*parts[:i], "$\\Xi_{77}$", *parts[i + 1 :]])
        elif re.fullmatch(r"[A-Za-z]+", part):
            for word in ["blorf", *KIND.get(part.lower(), [])]:
                new = [*parts[:i], like(word, part), *parts[i + 1 :]]
                # the article fits the word after it
                if i >= 2 and new[i - 1] == " " and new[i - 2].lower() in ("a", "an"):
                    new[i - 2] = like("an" if word[0] in "aeiou" else "a", new[i - 2])
                yield i, part, "".join(new)


def documented(text, i):
    """Whether docs/writing.md says that the part `i` has no effect."""
    parts = TOKEN.findall(text)
    before, after = "".join(parts[:i]), "".join(parts[i + 1 :])
    return any(re.search(b, before) and re.fullmatch(p, parts[i]) and re.search(a, after) for b, p, a in FREE)


def without(text, i):
    """The statement without the sentence of its part `i`."""
    at = len("".join(TOKEN.findall(text)[:i]))
    out, start = [], 0
    for s in sentences(text):
        if not start <= at < start + len(s):
            out.append(s)
        start += len(s)
    return "".join(out).strip()


def statements():
    with open(os.path.join(ROOT, "scripts", "prose_cases.txt"), encoding="utf-8") as f:
        cases = [c for c in f.read().splitlines() if c.strip() and not c.startswith("#")]
    return list(dict.fromkeys([*pairs.statements(), *cases]))


def test(read, every=1):
    texts = statements()[::every]
    res = {t: r for t, r in zip(texts, read(texts)) if r["read"]}
    cases = [(t, i, part, new) for t in res for i, part, new in changed(t)]
    meaning = lambda r: (r["claims"], r["definitions"])
    kept = []
    for (t, i, part, new), r in zip(cases, read([c[3] for c in cases])):
        if r["read"] and meaning(r) == meaning(res[t]):
            kept.append((t, i, part, new))
        else:
            yield "right", new, []
    for (t, i, part, new), r in zip(kept, read([without(t, i) or "$1=1$." for t, i, _, _ in kept])):
        unused = documented(t, i) or r["read"] and meaning(r) == meaning(res[t])
        yield "right" if unused else "ignored", new, [f"`{part}` is ignored", *res[t]["claims"]]
