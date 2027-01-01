"""Every word counts: in a statement that is read, a word or a formula is exchanged, and the reading has to change.

Each word is exchanged for one that no form knows, and for known words of its kind (`KINDS`), each formula for an unknown symbol. Then
the statement is not read, or it is read as something else. A word that can be exchanged without an effect was `ignored`, unless the
statement has the same reading without the sentence, or the part of it, in which the word stands (`shorter`: a hypothesis that no claim
uses), or the check names the passage in which it stands (`passed over, no claim says it: …`), or docs/writing.md says that the word has no
effect there (`FREE`). A letter that the statement names once may have any name."""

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
# (the words of a name: no condition among them)
NAME = r"(?:(?!\b(?:set|for|if|where|with|when|on|in|such|that|which)\b)[^.,])*"
FREE = [
    # a letter that no phrase introduces is introduced where a formula uses it first
    (rf"\bLet ({FORMULA}(,|,? and) )*$|\b(sequence|integer|number) $", FORMULA, r""),
    # words that name the formula after them
    (r"\b[Tt]he ([a-z]+ )*$", r"[a-z]+", r"^( (?!(of|in|on|to|from|with|at|by|for|is|are|has|have)\b)[a-z]+)* \$"),
    # the name of an object that a formula defines, and what this name says of other objects
    (rf"\bdenote the ([a-z]+ )*{FORMULA} of ({FORMULA} and )?$", FORMULA, r""),
    (r"\bwe (call|refer to)\b[^.;]*$", r".*", r""),
    # a formula with `:=` in a sentence of prose defines its left side
    (r"\. $", r"We", r"^ set (\\\[m:=|\$m\\coloneqq)"),
    # a letter that a condition introduces too, `Let $x$ and $y$ be real numbers. If $x$ and $y$ belong to $A$, …`, or that nothing else names
    (rf"\blet ({FORMULA} and )?$", FORMULA, r"^ be (a real number|real numbers)\. (If |Then \$f\(x(,y)?\)=0\$ for \$x)"),
    (rf"\. If {FORMULA} (belongs to {FORMULA} )?and $", FORMULA, r"^ belongs? to "),
    (r"\bto the same limit $", FORMULA, r""),
    # a letter in force that a phrase names beside a new one and says nothing new of, `Let $x\in[8,9]$. Suppose that $x$ and $y$ are real numbers.`
    (r"\bLet \$x(_1)?\\in\[8,9\]\$\. Suppose that $", r"\$x(_1)?\$", r"^ and \$(y|x_2)\$ are real numbers\."),
    # what is restated (`Suppose that $x$ is very large, that is, $x>100$.`), a reason in words, the heading of a proof
    (r"", r".*", r"^[^.]*(, that is,|, i\.e\.,|; that is,|\(that is,)"),
    (r"\bbecause [^.$]*$", r"[a-z]+", r"^[^$]*(\.$|, we have \$)"),
    (r"\\(begin\{proof\}\[|subsection\{)[^\]}]*$", r"[A-Za-z]+", r""),
    # the formula of an interval says which of its ends belong to it, `the half-closed interval $(0,1]$`, and its ends say $a<b$
    (r"", r"half", r"^-(closed|open) interval \$"),
    (r"\bhalf-$", r"closed|open", r"^ interval \$"),
    (r"\bfor all real numbers $|\bFor all real numbers $", r"\$a<b\$", r"\$\[a,b\]\$"),
    # the words of a name that a formula defines: `The \emph{weight} of a real number $x$ with $x>1$ is $w(x)=e$.` defines `$w(x)$` for these numbers
    (r"\\emph\{[a-z ]+\} $", r"of", r""),
    (r"\\emph\{[a-z ]+\} of $", r"an?|any|the", r""),
    (r"\\begin\{definition\}For [^.]*, $", r"the", r"^ \\emph\{"),
    (r"\\begin\{definition\}For [^.]*, the \\emph\{[a-z ]+\} of $", FORMULA, r"^ is \$"),
    # a reason in words in front of a statement, `By the argument in the first case, $x\le7$.`
    (r"(^|\. )By [a-z ]*$", r"[a-z]+", r"^[a-z ]*, "),
    (r"\b(For|With) (this )?$", r"this|reason", r"^( reason| notation)?, "),
    (r"(^|\. )(A )?$", r"A|direct", r"^( direct)? computation shows that "),
    # `Let $d$ be the square root of $a$.` introduces a new `$a$`
    (rf"\bLet {FORMULA} be the [a-z ]+ of $", FORMULA, r""),
    # `both $A$ and $B$, or $C$`, `either $A$ and $B$, or $C$`
    (r"", r"both|either", r"^ [^,.]* and [^,.]*,? or "),
    # `at least one of $a$ or $b$`, `at least one of $a$ and $b$`, `exactly one of $a>0$ or $b>0$ holds`
    (rf"\b((at least|at most|exactly) one|none) of ({FORMULA}, )*{FORMULA} $", r"and|or", r""),
    # the label of an item is a name
    (r"\\item\[[^\]]*$", r"[A-Za-z]+", r"^[^\[\]]*\]"),
    # a letter that a condition or a range in front introduces, and that a phrase behind the statement names once more
    (r"\bIf [^.]*, where [^.]*$|\bif [^.]*, where [^.]*$|\bIf [^.]* for all real numbers [^.]*$", FORMULA, r"^( are real numbers)?\.$"),
    # words in front of `so` are a reason, and `this case` is the condition in force, `In this case the region is empty, so $x\le7$.`
    (r"(\.|\{proof\}) $|\bIn (this (case ([a-z]+ )*)?)?$", r"[A-Za-z]+", r"^( this)?( case)?( the)?( region)?( is)?( empty)?, so \$x\\le7\$"),
    # a letter that the claim binds itself, `Let $n$ be a positive integer. Then $a_n>0$ for all $n\ge1$.`
    (r"\blet \$n\$ be a $", r"positive", r"^ integer\. Then \$a_n>0\$ for all \$n\\ge1\$"),
    # what a contradiction is with, where this is no statement
    (r"\bThis contradicts [^.]*$", r".*", r"^[^.]*\."),
    # the name of what a formula defines, `Let $c=5$ be the critical constant.`, `We write $x^+=\max\{x,0\}$ for the positive part of $x$.`
    (rf"\$[^$]*(=|\\coloneqq)[^$]*\$ (be|denote|for) (the|its) {NAME}$", r"[A-Za-z]+|\$n\$", r""),
    (r"\bdenote the set of the first \$n\$ $", r"positive", r"^ integers\."),
    (rf"\bWe call \$[^$]*\\coloneqq[^$]*\$ the {NAME}$", r"[a-z]+", r""),
    (rf"\bWe call \$[^$]*\\coloneqq[^$]*\$ the midpoint of ({FORMULA} and )?$", FORMULA, r""),
    (r"\bbe the ([a-z]+ )*$", r"[a-z]+", r"^( (?!(for|of|with|on|in)\b)[a-z]+)* \$[a-z]\(x\)="),
    # the words around an emphasized name, where the formula says what is defined: `the \emph{energy} at time $t\ge0$`, `the \emph{gap} between two real numbers $x$ and $y$`
    (r"\\emph\{[a-z ]+\}[^.]*$", r"at|time|between|two|from|to|a|circle|radius", r"^[^.]* is "),
    (r"(^|\. |, |, and |\}|\n)$", r"[Tt]he|its", r"^ \\emph\{"),
    (r"\\emph\{[a-z ]+\} of $", FORMULA, r"^ is \$"),
    (r"\\emph\{[a-z ]+\} of (a parameter )?\$[a-z]\$ $", r"is", r"^ \$[a-zE]\([a-z]\)\\coloneqq"),
    (r"\\emph\{[a-z ]+\} of a (parameter|circle with radius) $", FORMULA, r"^ is \$"),
    (r"\\emph\{weight\} of $", r"real", r"^ \$x>1\$"),
    (r"\\emph\{number\} of $", r"elements", r"^ \$x\$ of a finite set"),
    (r"\\emph\{number\} of elements \$x\$ of a finite set \$A\$ (of real (numbers )?)?$", r"of|numbers|with", r""),
    (r"\\emph\{distance\} of [^.]* to $", r"\$0\$", r"^ is \$d\(x\)"),
    (r"\\emph\{gap\} of a pair $", FORMULA, r"^ of real numbers"),
    # a definition with `:=` in the running text
    (r"(^|\\end\{definition\}\s*)$", r"For", rf"^ an? [a-z ]*{FORMULA}, (the \\emph|let\s\\\[[a-z]\([A-Z]\)\\coloneqq)"),
    (r"\bFor a copula \$C\$, $", r"let", r"^\s\\\[[a-z]\([A-Z]\)\\coloneqq"),
    (r"^$", r"We", r"^ define \$[a-z]\\coloneqq"),
    (r"\\end\{definition\}\s*(The first [a-z ]*|The )?$", r"[A-Za-z]+", r"^[a-z ]*, for every copula \$C\$,\s\\\["),
    (r"\bThe first [a-z ]*, for every copula $", r"\$C\$", r"^,\s\\\["),
    # a letter that nothing else introduces is a number of the kind that its name says
    (rf", where ({FORMULA} and )?$", FORMULA, r"^ (is an integer|is a real number|are real numbers)\b"),
    (r"^(If|Suppose that) $", r"\$a\$", r"^ and \$b\$ are real numbers (such that|with) \$ax"),
    (r"\bFor all real numbers $", r"\$x\$", r"^ and \$y\$, where \$x\$ is positive"),
    (r"\bIf a function $", FORMULA, r"^ is differentiable, then it is "),
    (r"\bhomes in on $", FORMULA, r"^, then "),
    # a letter that the claim does not use, or that it binds itself
    (r"\bFor all real numbers (\$x\$ and )?$", FORMULA, r"^( and \$y\$)?, we have \$[xy]\^2\\ge0\$"),
    (r"\bLet \$x\$( and \$y\$)? be (a )?$", r"real", r"^ numbers? and \$A\$ be a set of real numbers\."),
    (r"\bbe a function and (\$x\$ be a )?$", r"\$x\$|real", r"^( be a real)? number\."),
    (r"\blet $", r"\$x\$", r"^ and \$x_0\$ be real numbers\."),
    (r"\blet \$c\$ be a real number and let $", r"\$\(a_n\)\$", r"^ be a sequence of real numbers\. There (is|are) "),
    (r"\bLet \$n\$ be an? $", r"positive|nonzero|negative", r"^ integer\. For every \$n\\ge0\$"),
    (r"^Let \$n\\ge5\$ be an? $", r"integer", r"^\. Let \$\(a_n\)\$"),
    (rf"\bEvery [a-z ]+ $", FORMULA, r"^( of [^.]*)? (is|has) [^.]*\.\s*(If |\\end)"),
    (r"\bLet \$H\$ be a group and let $", r"\$G\$", r"^ be a group\."),
    (r"\bsubgroup of an abelian group $", r"\$G\$", r"^\. Then \$H\$ is normal"),
    (r"^Throughout, $", r"\$x\$", r"^ denotes a real number and "),
    (r"^Suppose that $", r"\$x\$", r"^ and \$y\$ are real numbers such that \$x>0\$ whenever "),
    (r"\bThere is a prime $", FORMULA, r"^ (dividing|that divides) \$2n\$\."),
    (r"^Throughout, \$n\$ denotes a $", r"positive", r"^ integer\. \\begin\{theorem\} Let \$\(a_n\)\$ "),
    # the subject of a condition that a formula says, `If $x$ and $y$ satisfy $x+y=1$, …`, and of a definition whose condition has `it`
    (rf"\b(If|Suppose that) ({FORMULA} and )?$", FORMULA, rf"^( and {FORMULA})? (satisfy|satisfies|(is|are) such that) "),
    (r"\b[Aa] function $", FORMULA, r"^ is (called \\emph\{)?smooth\}? if it is "),
    # the words around a display that defines its left side, `Let $\Phi$ be the function given by \begin{equation}\Phi(r)\coloneqq r^3.\end{equation}`
    (r"^(Let \$\\Phi\$ be the (function )?)?$", r"Let|function|given", r"^[^.]*\\begin\{equation\}(\\label\{[^}]*\})?\\Phi\(r\)\\coloneqq"),
    # a part of a convention that the statement does not use, or that says the usual meaning
    (r"\band by $", r"\$\\mathbb\{R\}\$", r"^ the set of real numbers\."),
    (r"\bintegers and $", r"\$\\mathbb\{N\}_0\$", r"^ the set of nonnegative integers\."),
    (r"^(Throughout|Here), (increasing (means |and decreasing always mean )(strictly )?)?$", r"increasing|strictly", r"^[^.]*\.[^.]* be (a )?decreasing( function)?\."),
    (r"^Throughout, increasing $", r"and", r"^ decreasing always mean "),
    (r"\bfor every $", r"continuous", r"^ function \$f\\colon\[0,1\]\\to\\mathbb\{R\}\$\."),
    # numbers of statements and of cases, and the kind of a result with a label
    (r"\b[Tt]he (following )?$", r"two|three", r"^ (statements|assertions|cases) are "),
    (r"\\textit\{Proof of $", r"Theorem", r"^~\\ref"),
    # words in front of `so` in a proof
    (r"(\.|\{proof\})\s[^.]*$", r"[A-Za-z]+", r"^( [a-z]+| \$x\$)*, so \$x\\le[07]\$\."),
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


def documented(text, i, passed):
    """Whether the check names the passage of the part `i` (`passed`: the passages that no claim says), or docs/writing.md says that the part has
    no effect."""
    parts = TOKEN.findall(text)
    before, after = "".join(parts[:i]), "".join(parts[i + 1 :])
    at = len(before)
    if any(m.start() <= at < m.end() for p in passed for m in re.finditer(re.escape(p), text)):
        return True
    return any(re.search(b, before) and re.fullmatch(p, parts[i]) and re.search(a, after) for b, p, a in FREE)


def shorter(text, i):
    """The statement without the sentence of its part `i`. Then without less: its part of `Let $b$ be an integer, and let …`, or the range
    in front of the sentence, `For $n=1$, we have …`."""
    at, start = len("".join(TOKEN.findall(text)[:i])), 0
    for s in sentences(text):
        if start <= at < start + len(s):
            break
        start += len(s)
    before, after, at = text[:start], text[start + len(s) :], at - start
    yield (before + after).strip()
    lets = [m.start() for m in re.finditer(r"(,? and|,) let ", s)]
    if lets and at < lets[0]:
        yield (before + " Let " + s[lets[0] :].split(" let ", 1)[1] + after).strip()
    for a, b in zip(lets, [*lets[1:], None]):
        if a <= at and (b is None or at < b):
            yield before + s[:a] + ("." if b is None else s[b:]) + after
    if (m := re.match(rf"\s*For {FORMULA}, ", s)) and at < m.end():
        yield (before + " " + s[m.end()].upper() + s[m.end() + 1 :] + after).strip()


def once(text, part):
    """Whether a formula is one letter, `$x$` or `$x_1$`, and the statement has no other formula with it (a statement with an environment is not looked at)."""
    letter = r"(?:\\[A-Za-z]+|[A-Za-z])(?:_(?:\d|\{\d+\})|'+)?"
    m = re.fullmatch(rf"\$({letter})\$", part)
    if not m or "\\begin{" in text:
        return False
    names = [x for p in TOKEN.findall(text) if "$" in p or p.startswith("\\[") for x in re.findall(letter, p)]
    return names.count(m[1]) == 1


def statements():
    with open(os.path.join(ROOT, "scripts", "prose_cases.txt"), encoding="utf-8") as f:
        cases = [c for c in f.read().splitlines() if c.strip() and not c.startswith("#")]
    return list(dict.fromkeys([*pairs.statements(), *cases]))


def test(read, part=slice(None)):
    alone, others = pairs.alone(read, statements()[part])
    yield from others
    res = dict(alone)
    cases = [(t, i, part, new) for t in res for i, part, new in changed(t)]
    meaning = lambda r: (r["claims"], r["definitions"])
    kept = []
    for (t, i, part, new), r in zip(cases, read([c[3] for c in cases])):
        if r["read"] and meaning(r) == meaning(res[t]):
            kept.append((t, i, part, new))
        else:
            yield "right", new, []
    less = [[x or "$1=1$." for x in shorter(t, i)] for t, i, _, _ in kept]
    reports = dict(zip(sum(less, []), read(sum(less, []))))
    for (t, i, part, new), texts in zip(kept, less):
        unused = documented(t, i, res[t]["passed"]) or once(t, part) or any(reports[x]["read"] and meaning(reports[x]) == meaning(res[t]) for x in texts)
        yield "right" if unused else "ignored", new, [f"`{part}` is ignored", *res[t]["claims"]]
