"""No hypothesis is lost: before the last sentence of a statement that is read, a hypothesis about a letter that this sentence names is put in.

Every claim about the letter is then made under this hypothesis, so a reading of the statement has to show it, by its number 17. The
statements are those of the other tests, and sentences that name a letter in one phrase alone (`for every divisor $d$ of $n$`)."""

import random
import re

from . import pairs, phrases, quantifiers

LETTER = r"(?:[A-Za-z]|\\[a-z]+)"
KIND = (
    r"(?:an? |two |three |any |arbitrary |fixed |distinct |positive |negative |nonnegative |nonzero |odd |even |real |rational |given )*"
    r"(?:integers?|real numbers?|numbers?|primes?|rational numbers?)\b"
)
# (a phrase, a statement about its letter), and statements, that name `$n$` or `$A$`
PHRASES = {
    "n": [
        ("for every divisor $d$ of $n$", "$d<50$"),
        ("for all divisors $d$ of $n$", "$d<50$"),
        ("for all divisors $d$ and $e$ of $n$", "$d<e+50$"),
        ("for all $d>n$", "$d<50$"),
        ("for every integer $d>n$", "$d<50$"),
        ("for every integer $d$ with $d>n$", "$d<50$"),
        ("for every $d\\in[1,n]$", "$d<50$"),
        ("for some integer $d>n$", "$d<50$"),
        ("whenever $n>3$", "$2<3$"),
        ("if $n>3$", "$2<3$"),
        ("whenever $n$ is even", "$2<3$"),
        ("for every real number $d\\ge n$", "$d<50$"),
        ("for every prime divisor $d$ of $n$", "$d<50$"),
        ("for every multiple $d$ of $n$", "$d<50$"),
    ],
    "A": [
        ("for every element $x$ of $A$", "$x<50$"),
        ("for all $x\\in A$", "$x<50$"),
        ("for every $x\\in A$", "$x<50$"),
        ("for some $x\\in A$", "$x<50$"),
        ("for some element $x$ of $A$", "$x<50$"),
        ("for all $x,y\\in A$", "$x<y+50$"),
        ("for all elements $x$ and $y$ of $A$", "$x<y+50$"),
        ("for every $x\\in A$ with $x>5$", "$x<50$"),
        ("for every subset $C$ of $A$", "$5\\notin C$"),
        ("whenever $x\\in A$", "$x<50$"),
    ],
}
STATEMENTS = {
    "n": [
        "there is a divisor $d$ of $n$ such that $d<50$",
        "there are divisors $d$ and $e$ of $n$ such that $d<e$",
        "there is an integer $d>n$ such that $d<50$",
        "there is no divisor $d$ of $n$ with $d<50$",
        "every divisor of $n$ is even",
        "some divisor of $n$ is even",
        "no divisor of $n$ is even",
        "there are infinitely many integers $d$ with $d>n$",
        "every integer $d>n$ is even",
        "there is $d>n$ with $d<50$",
        "there are integers $d$ and $e$ with $d+e=n$",
        "there is a unique integer $d$ with $2d=n$",
    ],
    "A": [
        "every element of $A$ is even",
        "some element of $A$ is even",
        "no element of $A$ is even",
        "there is $x\\in A$ with $x<50$",
        "there is an element $x$ of $A$ with $x<50$",
        "there are elements $x,y\\in A$ such that $x<y$",
        "there are $x,y\\in A$ with $x<y$",
        "every $x\\in A$ is even",
        "there is no $x\\in A$ with $x<50$",
        "there is a unique $x\\in A$ with $x<50$",
        "there is a real number $y$ such that $x<y$ for all $x\\in A$",
        "there is a real number $y$ such that every element of $A$ is less than $y$",
    ],
}
PLACES = [
    "Then {C}.",
    "Then $2<3$ if and only if {C}.",
    "Then {C} if and only if $2<3$.",
    "Then $2<3$ and {C}.",
    "Then {C} and $2<3$.",
    "Then $2<3$ or {C}.",
    "If {C}, then $2<3$.",
    "If $2<3$, then {C}.",
    "Then $2<3$ if {C}.",
    "Then $2<3$ only if {C}.",
    "Then there is an integer $k$ such that $k>4$ and {C}.",
    "Then {C} whenever $2<3$.",
    "Then it is not true that {C}.",
    "Then for every integer $k$ with $k>4$ we have $k>3$ and {C}.",
    "Then $2<3$ unless {C}.",
    "Then we have {C}.",
    "Then exactly one of $2<3$ and $3<2$ holds, and {C}.",
]
LET = {"n": "Let $n$ be an integer. ", "A": "Let $A$ be a set of real numbers. "}
# last sentences that claim nothing
NO_CLAIM = r"\s*(?:Let|Suppose|Assume|We say|We call|Define|Write|Put|Set|Denote|Fix|Consider|Take|Choose|Pick)\b"


def placed():
    """Claims in which one phrase alone names the letter, in every place."""
    for v in LET:
        clauses = list(STATEMENTS[v])
        for phrase, statement in PHRASES[v]:
            conditional = phrase.startswith(("whenever", "if"))
            for join in (", ",) if conditional else (", ", " we have "):
                clauses.append(phrase + join + statement)
            clauses.append(statement + " " + phrase)
        for clause in clauses:
            for place in PLACES:
                yield LET[v] + place.replace("{C}", clause)


def sentences(text):
    """The sentences of a text: a full stop outside a formula, or at the end of a display, before a capital letter or a formula, ends one."""
    out, current, formula, display = [], "", False, False
    for i, c in enumerate(text):
        formula ^= c == "$"
        current += c
        stop = c == "." and not display
        if c == "[" and re.search(r"(?<!\\)\\\[$", current):
            display = True
        elif display and current.endswith("\\]"):
            display, stop = False, bool(re.search(r"\.\s*\\\]$", current))
        if stop and not formula and re.match(r"\s+(?:[A-Z$]|\\)", text[i + 1 :]):
            if not re.search(r"\b(?:i\.e|e\.g|resp|a\.e|cf)\.$", current):
                out.append(current)
                current = ""
    return out + [current] if current.strip() else out


def introduced(sentence):
    """The letters that a sentence introduces, each with a hypothesis about it that has the number 17."""
    number, member = "${}\\neq 17$", "$17\\in {}$"
    value, inner, term = "${}(17)\\neq 18$", "${}(1/17)\\neq 18$", "${}_{{17}}\\neq 18$"
    forms = [
        (rf"({LETTER})\\subseteq\s*\\mathbb\{{R\}}", member),
        (rf"({LETTER}(?:,{LETTER})*)\\in\s*(?:\\mathbb\{{[RZQN]\}}|\[[^\]]*\])", number),
        (rf"({LETTER})\s*(?:>|\\ge|\\geq|<|\\le|\\leq|\\ne|\\neq)\s*-?\d+", number),
        (rf"({LETTER})\s*\\colon\s*\\mathbb\{{R\}}\s*\\to\s*\\mathbb\{{R\}}", value),
        (rf"({LETTER})\s*\\colon\s*\[0,1\]\s*\\to\s*\\mathbb\{{R\}}", inner),
    ]
    for part in re.split(r"(?:, and let|, let| and let|; let)\b", sentence):
        m = re.match(
            r"\s*(?:Let|let|Fix)?\s*((?:\$[^$]*\$(?:, and |, | and )?)+)\s*(?:be|denote|\.|$|with|such)?\s*([^.]*)",
            part,
        )
        if not m:
            continue
        words = m.group(2)
        head = re.sub(r"\$[^$]*\$", "M", words)
        for formula in re.findall(r"\$([^$]*)\$", m.group(1)):
            formula = formula.strip()
            if re.fullmatch(LETTER, formula):
                real = "numbers" in head or "\\mathbb{R}$" in words
                if re.search(r"\bsets?\b[^.]*\bof (?:real|rational) numbers|subsets? of M", head) and real:
                    yield formula, member.format(formula)
                elif re.search(r"\bfunctions?\b", head) and "M" not in head:
                    yield formula, value.format(formula)
                elif re.search(r"\bfunctions? on M", head) and "$[0,1]$" in words:
                    yield formula, inner.format(formula)
                elif re.match(KIND, head):
                    yield formula, number.format(formula)
                continue
            m2 = re.fullmatch(rf"\(?({LETTER})_\{{?([a-z])\}}?\)?(?:_\{{[^}}]*\}})?", formula)
            if m2 and "sequence" in head:
                yield m2.group(1), term.format(m2.group(1))
                continue
            for pattern, hypothesis in forms:
                m2 = re.fullmatch(pattern, formula)
                if m2:
                    for letter in m2.group(1).split(","):
                        yield letter, hypothesis.format(letter)
                    break


def names(letter, sentence, text="", number=False):
    """Whether a formula of the sentence has the letter: `$x''$` and `$x^*$` are other names, so is `$x_0$` where the text introduces it or `$x$` is a number, and
    `$(a_n)$` names no index."""
    formulas = " ".join(re.findall(r"\$([^$]*)\$", sentence) + re.findall(r"\\\[(.*?)\\\]", sentence, re.S))
    formulas = re.sub(r"\\text\{[^}]*\}", " ", formulas)
    for other in re.findall(r"\$(" + re.escape(letter) + r"_(?:\w|\{\w+\}))\$", text):
        formulas = formulas.replace(other, " ")
    if number:
        formulas = re.sub(re.escape(letter) + r"_(?:\w|\{\w+\})", " ", formulas)
    formulas = re.sub(r"\(([a-zA-Z])_\{?" + re.escape(letter) + r"\}?\)", r"(\1)", formulas)
    if letter.startswith("\\"):
        return re.search(re.escape(letter) + r"(?![a-zA-Z])", formulas) is not None
    return re.search(re.escape(letter) + r"(?!'|\^\*|\^\+)", re.sub(r"\\[a-zA-Z]+", " ", formulas)) is not None


def bound(letter, sentence, earlier):
    """Whether the sentence introduces the letter itself: a hypothesis about the letter of the earlier sentence is not about this one. In a range,
    `$x^2\\neq7$ for every $x\\in\\{3\\}$`, or in `there is $x\\in A$ such that $f(x)>1$ and $f(x)<4$`, where no comma parts a statement about the
    earlier letter."""
    # `There are integers $a<b$ …` after `Let $a$ be a real number.`: the noun says more than the earlier one, so this is another `$a$`
    if "integer" not in earlier and re.search(r"\b[Tt]here are integers \$" + re.escape(letter) + r"\s*<", sentence):
        return True
    phrase = r"\$" + re.escape(letter) + r"\\in\b"
    if re.search(r"\b(?:[Ff]or )?(?:[Ee]very|[Aa]ll|[Ee]ach|[Aa]ny) " + phrase + r"|\bthere (?:is|are|exists?) (?:no )?" + phrase + "[^,]*$", sentence):
        return True
    # `there is a real number $s$ such that …`, `No real number $s$ satisfies …`, `for all $a>1$ and $b>1$`, `for all integers $a>0$ and all integers $b>0$`
    relation = r"\s*(?:[<>]|\\(?:ge|le|geq|leq|ne|neq)(?![a-zA-Z]))"
    alone, start = r"\$" + re.escape(letter) + r"\$", r"\$" + re.escape(letter) + relation + r"[^$]*\$"
    kind = r"(?:an? |no |two )?(?:[a-z]+ )+"
    ranges = rf"\b[Ff]or (?:every|all|each|any|some) (?:[a-z]+ )*(?:\$[^$]*\$(?:, | and )(?:(?:every|all|each|any|some) (?:[a-z]+ )*)?)*(?:{start}|{alone})"
    # `For $n=-1$, we have …`, `for all $a>1$ and \[ b>1. \]`
    ranges += rf"|\b[Ff]or \${re.escape(letter)}=-?\d+\$|\bfor all \$[^$]*\$ and \\\[\s*{re.escape(letter)}{relation}"
    # `\[ x^2>1\qquad\forall x>1. \]`, `for all \[ a>1\quad\text{and}\quad b>1. \]`
    displays = rf"\\forall\s*{re.escape(letter)}(?![a-zA-Z])|\bfor (?:every|all|each|any) \\\[[^\]]*?(?<![a-zA-Z\\]){re.escape(letter)}{relation}"
    # `\[ x^2>1\quad\text{{for all }}x>1, \]`, `\sup_{{0<x<y}}f(x)`, `\sum_{{n=1}}^5a_n`, `\lim_{{x\to\infty}}f(x)`
    displays += rf"|\\text\{{\s*for all\s*\}}\s*{re.escape(letter)}{relation}|\\(?:sup|inf|max|min)_\{{0<{re.escape(letter)}<|\\sum_\{{{re.escape(letter)}=|\\lim_\{{{re.escape(letter)}\\to"
    return re.search(rf"\b[Tt]here (?:is|are|exists?) {kind}{alone}|\b(?:No|Every|Each|Some|Any) (?:[a-z]+ )+{alone}|{ranges}|{displays}", sentence) is not None


def extended(text):
    """The statement with a further hypothesis, for each letter that its last sentence names and does not introduce."""
    parts = sentences(text)
    if "\\begin{" in text or len(parts) < 2:
        return
    last = parts[-1]
    if re.match(NO_CLAIM, last) or re.search(r"\bcalled\b|\bdenote", last):
        return
    seen = set()
    for sentence in parts[:-1]:
        if re.match(r"\s*(?:%vocab \S+\n)?(?:Let|Fix)\b", sentence):
            for letter, hypothesis in introduced(sentence.split("\n")[-1]):
                number = hypothesis.endswith("\\neq 17$")
                if letter not in seen and names(letter, last, text, number) and not bound(letter, last, sentence):
                    seen.add(letter)
                    yield "".join(parts[:-1]).rstrip() + " Suppose that " + hypothesis + ". " + last.strip()


def test(read, part=slice(None)):
    some = random.Random(7).sample([t for t, _ in phrases.sentences()], 6000)
    texts = list(dict.fromkeys([*pairs.statements(), *(t for t, _ in quantifiers.sentences() if t), *placed(), *some]))[part]
    alone, others = pairs.alone(read, texts)
    yield from others
    cases = [x for t, r in alone if r["claims"] for x in extended(t)]
    for x, r in zip(cases, read(cases)):
        shown = any("17" in c for c in r["claims"])
        yield "unread" if not r["read"] else "right" if shown else "lost", x, r["claims"]
