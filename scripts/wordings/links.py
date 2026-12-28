"""Words that link a statement to the text around it: openings, reasons and consequences, restatements.

An opening (`Moreover,`, `This shows that`, `It is easy to see that`) says nothing: the sentence has the reading of its statement. A reason given by a
formula is a claim before the statement that it supports (`$A$, since $B$`), a reason in words asserts nothing, and a consequence (`$A$, so $B$`) is the
next claim. The front of the sentence holds for both. After `that is`, the restatement of an assumption, a condition in front or a definition counts, after
several conditions all of them and the restatement, and of a statement both are claimed, also of a statement with its condition (`$A$ if $B$, that is, if $C$`)."""

import itertools

from . import pairs

CONTEXT = "Let $x$ and $y$ be real numbers and let $n$ be an integer. "
FIRST = "$x+0=x$"
FORMULAS = ["$x^2\\ge0$", "$x+y=y+x$"]
STATEMENTS = [
    *FORMULAS,
    "$n^2+n$ is even",
    "for every integer $k$ we have $k^2\\ge k$",
    "if $x>1$, then $x^2>1$",
    "there is a real number $z$ with $z>x$",
    "every integer $k$ satisfies $k^2\\ge k$",
    "$z^2\\ge0$ for every real number $z$",
    "$x>0$ if and only if $-x<0$",
    "$x<y$ implies $x<y+1$",
]
# adverbs before a statement, with a comma and without one
ADVERBS = """Hence|Thus|Therefore|So|Consequently|Accordingly|As a consequence|As a result|Moreover|Furthermore|In addition|Also|Indeed|Similarly|Likewise|
Conversely|Finally|Next|Now|First|Second|In particular|In fact|More precisely|Clearly|Obviously|Evidently|Trivially|Certainly|Of course|
On the other hand|In contrast|However|Nevertheless|Still|Yet|But|And|By definition|By assumption|In summary|Then"""
# phrases that announce a statement
ANNOUNCED = """Note that|Notice that|Observe that|Recall that|Note also that|Note, however, that|First note that|Now observe that|Let us note that|We note that|
We observe that|We see that|We find that|We know that|We conclude that|We deduce that|We infer that|We obtain that|We claim that|We prove that|
We show that|We now show that|We first show that|We have shown that|We will show that|We can show that|We emphasize that|We remark that|One has that|
One sees that|One can check that|One easily checks that|It follows that|It then follows that|Hence it follows that|It turns out that|It is clear that|
It is easy to see that|It is easy to check that|It is not hard to see that|It is well known that|It is easily seen that|It can be shown that|
This implies that|This shows that|This means that|This proves that|This gives that|This yields that|This is because|Our claim is that|
A direct computation shows that"""
# phrases before a formula or `there is`
HAVE = "We have|We also have|We then have|We thus have|We now have|We must have|Hence we have|Now we have|One has|We get|We obtain|This implies|This gives|This yields"

# consequences: the first statement, then the second one
CONSEQUENCES = [
    "{A}, so {B}",
    "{A}, so that {B}",
    "{A}, hence {B}",
    "{A}, and hence {B}",
    "{A} and hence {B}",
    "{A}, and so {B}",
    "{A} and thus {B}",
    "{A}, and therefore {B}",
    "{A}; hence {B}",
    "{A}; therefore, {B}",
    "{A}, which implies that {B}",
    "{A}, which shows that {B}",
    "{A}, which means that {B}",
    "{A}, implying that {B}",
    "{A}, and this shows that {B}",
    "{A}, that is, {B}",
    "{A}, i.e., {B}",
    "{A}, while {B}",
    "{A}, whereas {B}",
]
# reasons: the first statement supports the second one
REASONS = [
    "since {A}, {B}",
    "since {A}, we have {B}",
    "since {A}, it follows that {B}",
    "since {A}, we conclude that {B}",
    "as {A}, we have {B}",
    "because {A}, {B}",
    "because {A}, we have {B}",
    "{B}, since {A}",
    "{B} since {A}",
    "{B}, because {A}",
    "{B} because {A}",
    "{B}, as {A}",
]
FROM = [
    "from {A} we get {B}",
    "from {A} it follows that {B}",
    "it follows from {A} that {B}",
    "in view of {A}, we have {B}",
    "{B} because of {A}",
]
WORDS = ["$n$ is odd", "$x$ is positive", "every integer is a real number", "the function is continuous"]
# (the front of the sentence, two statements under it)
FRONTS = [
    ("", "$x+1>x$", "$x+2>x$"),
    ("", "$x+1>x$", "$n^2+n$ is even"),
    ("", "$n^2+n$ is even", "$n^2+n+1$ is odd"),
    ("", "$n^2+n$ is even", "$x+2>x$"),
    ("if $x>1$, then ", "$x^2>1$", "$x^2+1>2$"),
    ("if $n$ is odd, then ", "$n^2$ is odd", "$n^2+1$ is even"),
    ("for every real number $z>1$, ", "$z^2>1$", "$z^2+1>2$"),
    ("for every real number $z>1$ we have ", "$z^2>1$", "$z^2+1>2$"),
    ("for all integers $k$ and $m$, ", "$k+m=m+k$", "$2(k+m)=2k+2m$"),
]

# restatements: (the sentence, its plain form); `{P}` is explained by `{Q}`
SPELLINGS = [", that is, {r}", ", i.e., {r}", ", i.e.\\ {r}", "; that is, {r}", " (that is, {r})", " (i.e., {r})", ", that is {r}"]
CONDITIONS = [
    ("$x>5$", "$x-5>0$", "$x>4$"),
    ("$x$ is large", "$x>5$", "$x>4$"),
    ("$x$ is positive", "$x>0$", "$x+1>1$"),
    ("$n$ is even", "$n=2k$ for some integer $k$", "$n^2$ is even"),
    ("$n$ is even", "there is an integer $k$ with $n=2k$", "$n^2$ is even"),
    ("$n$ is good", "$n^2>4$", "$n\\ne0$"),
    ("$x$ and $y$ are far apart", "$|x-y|>3$", "$x\\ne y$"),
    ("$x>5$", "$x$ is greater than $5$", "$x>4$"),
    ("$x>5$ or $x<-5$", "$|x|>5$", "$x\\ne0$"),
]
# conditions that no reading knows, and those that say the same as the words behind `that is`
INFORMAL = ["$x$ is large", "$n$ is good", "$x$ and $y$ are far apart"]
EQUAL = [
    ("$x$ is positive", "$x>0$"),
    ("$x>5$", "$x$ is greater than $5$"),
    ("$n$ is even", "$n=2k$ for some integer $k$"),
    ("$n$ is even", "there is an integer $k$ with $n=2k$"),
]
RESTATED = [
    ("Suppose that {P}{that Q}. Then {S}.", "Suppose that {Q}. Then {S}."),
    ("Assume that {P}{that Q}. Then {S}.", "Suppose that {Q}. Then {S}."),
    ("Then {S} if {P}{that if Q}.", "Then {S} if {Q}."),
    ("Then {S} whenever {P}{that whenever Q}.", "Then {S} whenever {Q}."),
    ("If {P}{that if Q}, then {S}.", "If {Q}, then {S}."),
]
# several conditions, the restatement of the last one, and a statement
SEVERAL = [
    ("$y>0$ and $x>5$", "$x-5>0$", "$x+y>5$"),
    ("$x>0$ and $y>0$", "$x$ and $y$ are positive", "$x+y>0$"),
    ("$y>0$ and $x$ is positive", "$x>0$", "$x+y>0$"),
    ("$n$ is odd and $n$ is positive", "$n>0$", "$n\\ne2$"),
    ("$y>0$ and $x$ is large", "$x>5$", "$x+y>5$"),
    ("$y$ is large and $x$ is positive", "$x>0$", "$x+y>5$"),
    ("$x>0$, $y>0$, and $x+y<1$", "$x<1-y$", "$x<1$"),
    ("every integer is large and $x$ is positive", "$x>0$", "$x+1>1$"),
]
# (`Then $S$ if $P$, that is, if $Q$.` states it under the conditions and under the restatement, where the two are different)
TWICE = [("$y>0$ and $x>5$", "$x-5>0$")]
ALL = [
    ("Suppose that {P}{that Q}. Then {S}.", "Suppose that {P}. Suppose that {Q}. Then {S}."),
    ("Suppose that {P}{that that Q}. Then {S}.", "Suppose that {P}. Suppose that {Q}. Then {S}."),
    ("If {P}{that Q}, then {S}.", "If {P} and {Q}, then {S}."),
    ("If {P}{that if Q}, then {S}.", "If {P} and {Q}, then {S}."),
    ("Then {S} if {P}{that if Q}.", "Then {S} if {P} and {Q}."),
    ("Let $a$ be a real number such that {P}{that Q}. Then {S}.", "Let $a$ be a real number such that {P}. Suppose that {Q}. Then {S}."),
    ("For every real number $a$ such that {P}{that Q}, we have {S}.", "For every real number $a$ such that {P} and {Q}, we have {S}."),
]
# definitions: the condition is restated
DEFINED = [
    ("$x>5$", "$x-5>0$"),
    ("$x$ is positive", "$x>0$"),
    ("$x$ is large", "$x>5$"),
    ("it is large", "$x>5$"),
]
# definitions with several conditions: they hold with the restatement
DEFINED_SEVERAL = [
    ("$x>0$ and $x<1$", "$0<x<1$"),
    ("it is positive and $x<1$", "$0<x<1$"),
    ("$x$ is positive and $x$ is large", "$x>5$"),
    ("it is large and it is positive", "$x>0$"),
    ("$x>0$, $x<1$, and $x\\ne\\frac12$", "$0<x<1$"),
    ("$x$ is positive and $x<9$", "if $x>0$"),
]
DEFINITIONS = [
    "A real number $x$ is called \\emph{{tame}} if {c}.",
    "A real number $x$ is \\emph{{tame}} if {c}.",
    "We say that a real number $x$ is \\emph{{tame}} if {c}.",
    "We call a real number $x$ \\emph{{tame}} if {c}.",
    "Let $x$ be a real number. We say that $x$ is \\emph{{tame}} if {c}.",
]
USED = "\n\\begin{theorem}\nLet $z$ be a tame real number. Then $z>0$.\n\\end{theorem}"
# assumptions after words that add them, and after words that begin another case
ADDED = [
    "Suppose further that",
    "Moreover, suppose that",
    "Furthermore, assume that",
    "In addition, suppose that",
    "We also assume that",
    "We further suppose that",
    "Thus suppose that",
    "Hence assume that",
]
INSTEAD = ["Suppose now that", "Now suppose that", "We now assume that", "Next, suppose that"]
ASSUMED = [
    ("$x>0$", "$x^3>0$", "$y>0$", "$x+y+7\\ne0$"),
    ("$n$ is odd", "$n^2$ is odd", "$n>3$", "$n^2>9$"),
    ("$x>5$", "$x>4$", "$x<9$", "$x^2\\ne90$"),
]


def words(text):
    return [w.strip() for w in text.replace("\n", "").split("|")]


def cap(s):
    return s[:1].upper() + s[1:]


def proof(text):
    return f"\\begin{{theorem}}\n{CONTEXT}Then {FIRST}.\n\\end{{theorem}}\n\\begin{{proof}}\n{text}\n\\end{{proof}}"


def openings():
    """(the statement after an opening, the statement)"""
    for s in STATEMENTS:
        for w in words(ADVERBS):
            for comma in ("", ",") if w not in ("And", "Then") else ("",):
                yield f"{w}{comma} {s}.", f"Then {s}."
        for w in words(ANNOUNCED):
            yield f"{w} {s}.", f"Then {s}."
        if s in FORMULAS or s.startswith("there"):
            for w in words(HAVE):
                if s in FORMULAS or "This" not in w:
                    yield f"{w} {s}.", f"Then {s}."


def links():
    """(two statements linked by words, the same statements one after the other)"""
    for front, a, b in FRONTS:
        both = " ".join(cap(f"{front}{s}.") if front else f"Then {s}." for s in (a, b))
        alone = cap(f"{front}{b}.") if front else f"Then {b}."
        fact = " " not in a.replace("$", "") and a.startswith("$")
        for form in CONSEQUENCES:
            yield cap(front + form.format(A=a, B=b)) + ".", both
        for form in REASONS + (FROM if fact else []):
            if front.endswith("have ") and not form.startswith("{B}"):
                continue
            yield cap(front + form.format(A=a, B=b)) + ".", both if fact else alone
        for form, w in itertools.product(REASONS, WORDS):
            if not (front.endswith("have ") and not form.startswith("{B}")):
                yield cap(front + form.format(A=w, B=b)) + ".", alone


def restatements():
    for cases, forms in ((CONDITIONS, RESTATED), (SEVERAL, ALL)):
        for (p, q, s), (form, plain), spelling in itertools.product(cases, forms, SPELLINGS):
            # (`$A$ or $B$` is restated by the words that repeat the word before them)
            that = "that " if form.startswith(("Suppose", "Assume")) and " or " in p else ""
            said = {"{that Q}": that + q, "{that that Q}": "that " + q, "{that if Q}": "if " + q, "{that whenever Q}": "whenever " + q}
            for k, r in said.items():
                form = form.replace(k, spelling.replace("{r}", r))
            if form.startswith("Then ") and cases is CONDITIONS and p not in INFORMAL and (p, q) not in EQUAL:
                plain = plain.replace("{Q}", "{P}") + " " + plain
            if form.startswith("Then ") and (p, q) in TWICE:
                plain = plain.replace(" and {Q}", "") + " " + plain
            if "," in p:
                plain = plain.replace("{P} and {Q}", "{P}, and {Q}")
            yield tuple(CONTEXT + t.replace("{P}", p).replace("{Q}", q).replace("{S}", s) for t in (form, plain))
    for (p, q), form, spelling in itertools.product(DEFINED + DEFINED_SEVERAL, DEFINITIONS, SPELLINGS):
        plain = f"{p} and {q.removeprefix('if ')}" if (p, q) in DEFINED_SEVERAL else q
        yield tuple(
            "\\begin{definition}\n" + form.format(c=c) + "\n\\end{definition}" + USED for c in (p + spelling.replace("{r}", q), plain)
        )


def assumptions():
    for a, s, b, t in ASSUMED:
        first = f"{CONTEXT}Suppose that {a}. Then {s}."
        for w in ADDED:
            yield f"{first} {w} {b}. Then {t}.", f"{first} Suppose that {b}. Then {t}."
        for w in INSTEAD:
            yield f"{first} {w} {b}. Then {t}.", f"{first} Now suppose that {b}. Then {t}."


def sentences():
    """(the text, its plain form)"""
    for text, plain in openings():
        yield f"{CONTEXT}Then {FIRST}. {text}", f"{CONTEXT}Then {FIRST}. {plain}"
        yield proof(text), proof(plain)
    for text, plain in links():
        yield CONTEXT + text, CONTEXT + plain
        yield proof(text), proof(plain)
    yield from restatements()
    yield from assumptions()


def test(read, part=slice(None)):
    cases = [c for c in dict.fromkeys(sentences()) if c[0] != c[1]][part]
    texts = list(dict.fromkeys(t for c in cases for t in c))
    res = dict(zip(texts, read(texts)))
    for text, plain in cases:
        r, p = res[text], res[plain]
        if not r["read"]:
            yield "unread", text, []
        elif not p["read"]:
            yield "alone", text, [r["claims"], "the plain form is not read:", plain]
        else:
            yield "right" if pairs.same(r, p) else "wrong", text, [*r["claims"], "the plain form:", *p["claims"]]
