"""Statements made of statements: sentences built from connectives, quantifiers and commas.

Each pattern has the meanings that a reader gives it. The reading of Leanify is evaluated in small models (truth values for the
atoms, a set `S` of at most two elements) and compared with them. `wrong`: read as something else. `guess`: read although the
sentence has several meanings and nothing in it says which (its pattern has no meaning here): it has to be refused."""

import itertools
import re
from .formulas import Bad, Parser

ATOMS = {
    "A": ("$a>1$", "$a$ is positive"),
    "B": ("$b>2$", "$b$ is negative"),
    "C": ("$c>3$", "$c$ is nonnegative"),
    "D": ("$d>4$", "$d$ is nonpositive"),
    "P": ("$f(x)>6$", "$f(x)$ is positive"),
    "Q": ("$f(x)>7$", "$f(x)$ is negative"),
}
# the atoms in wordings that only the steps of Leanify/Natural.lean read
NATURAL = {
    "A": ("the number $a$ is positive", "$a$ is a positive number"),
    "B": ("the number $b$ is negative", "$b$ is a negative number"),
    "C": ("the number $c$ is nonnegative", "$c$ is a nonnegative number"),
    "D": ("the number $d$ is nonpositive", "$d$ is a nonpositive number"),
    "P": ("the number $f(x)$ is positive", "$f(x)$ is a positive number"),
    "Q": ("the number $f(x)$ is negative", "$f(x)$ is a negative number"),
}
T = []  # (sentence pattern with {A} …, [meanings])


def t(s, *m, only=None):
    T.append((s, list(m), only))


imp = lambda p, q: f"(not ({p}) or ({q}))"
iff = lambda p, q: f"(bool({p}) == bool({q}))"
ALL = lambda p: f"all(({p}) for z in S)"
EX = lambda p: f"any(({p}) for z in S)"
P, Q = "P[z]", "Q[z]"

# conjunction, disjunction
t("{A} and {B}", "A and B")
t("{A} or {B}", "A or B")
t("{A}, {B}, and {C}", "A and B and C")
t("{A}, {B} and {C}", "A and B and C")
t("{A}, {B}, or {C}", "A or B or C")
t("{A} or {B} or {C}", "A or B or C")
t("{A} and {B} and {C}", "A and B and C")
t("both {A} and {B}", "A and B")
t("either {A} or {B}", "A or B", "A != B")
t("{A}, or {B}", "A or B")
t("{A}, and {B}", "A and B")
t("{A} but {B}", "A and B")
t("{A}, but {B}", "A and B")
t("{A}, while {B}", "A and B")
t("{A}, whereas {B}", "A and B")
t("{A}; {B}", "A and B")
t("{A}; moreover, {B}", "A and B")
t("{A}, and moreover {B}", "A and B")
t("{A} and also {B}", "A and B")
t("{A} and {B} or {C}")
t("{A} or {B} and {C}")
t("{A} and {B}, or {C}", "(A and B) or C")
t("{A} or {B}, and {C}", "(A or B) and C")
t("{A}, or {B} and {C}", "A or (B and C)")
t("{A}, and {B} or {C}", "A and (B or C)")
t("{A}, or both {B} and {C}", "A or (B and C)")
t("{A} and either {B} or {C}", "A and (B or C)", "A and (B != C)")
t("either {A} or both {B} and {C}", "A or (B and C)", "A != (B and C)")
t("{A} or {B}, and {C} or {D}", "(A or B) and (C or D)")
t("{A} and {B}, or {C} and {D}", "(A and B) or (C and D)")
t("{A} or both {B} and {C}", "A or (B and C)")
# conditions
for w in ("if", "whenever", "when", "provided that"):
    t("{A} " + w + " {B}", imp("B", "A"))
    t("{A} " + w + " {B} and {C}", imp("B and C", "A"))
    t("{A} " + w + " {B} or {C}", imp("B or C", "A"))
    t("{A} " + w + " {B}, {C}, and {D}", imp("B and C and D", "A"))
    t("{A} and {B} " + w + " {C}")
    t("{A}, and {B} " + w + " {C}", "A and " + imp("C", "B"))
    t("{A} and {B}, " + w + " {C}", imp("C", "A and B"))
    t("{A} or {B} " + w + " {C}", imp("C", "A or B"))
    t("{A} " + w + " {B}, and {C}", imp("B", "A") + " and C")
    t("{A} " + w + " {B} and {C} " + w + " {D}", imp("B", "A") + " and " + imp("D", "C"))
    t("{A} " + w + " {B}, and {C} " + w + " {D}", imp("B", "A") + " and " + imp("D", "C"))
    t("both {A} and {B} " + w + " {C}", imp("C", "A and B"))
    t("{A} and {B} hold " + w + " {C}", imp("C", "A and B"))
    t("{A}, {B}, and {C} " + w + " {D}")
    t("{A}, {B}, and {C}, " + w + " {D}", imp("D", "A and B and C"))
    t("{A}, " + w + " {B}", imp("B", "A"))
    t("{A} and {B} " + w + " {C} and {D}")
    t("{A} " + w + " {B} but {C}")
    t("{A} or {B}, " + w + " {C}", imp("C", "A or B"))
    t("{A}, or {B} " + w + " {C}", imp("C", "A or B"))
    t("{A}, {B} " + w + " {C}", "A and " + imp("C", "B"))
    t("{A}, {B}, {C} " + w + " {D}")
t("{A} unless {B}", "A or B")
t("{A} unless {B} and {C}", "A or (B and C)")
t("{A} unless {B} or {C}", "A or B or C")
t("{A} and {B} unless {C}")
t("{A}, and {B} unless {C}", "A and (B or C)")
t("{A} and {B}, unless {C}", "(A and B) or C")
t("{A}, {B} unless {C}", "A and (B or C)")
t("{A}, {B} only if {C}", "A and " + imp("B", "C"))
t("{A} or {B} unless {C}", "A or B or C")
t("unless {A}, {B}", "A or B")
t("{A} only if {B}", imp("A", "B"))
t("{A} only if {B} and {C}", imp("A", "B and C"))
t("{A} only if {B} or {C}", imp("A", "B or C"))
t("{A} and {B} only if {C}")
t("{A}, and {B} only if {C}", "A and " + imp("B", "C"))
t("{A} or {B} only if {C}")
t("{A} only if {B}, and {C}", imp("A", "B") + " and C")
t("{A} and {B} hold only if {C}", imp("A and B", "C"))
# if … then
t("if {A}, then {B}", imp("A", "B"))
t("if {A} then {B}", imp("A", "B"))
t("if {A}, {B}", imp("A", "B"))
t("if {A} and {B}, then {C}", imp("A and B", "C"))
t("if {A} or {B}, then {C}", imp("A or B", "C"))
t("if {A}, then {B} and {C}", imp("A", "B and C"))
t("if {A}, then {B} or {C}", imp("A", "B or C"))
t("if {A}, then {B}, and {C}", imp("A", "B and C"))
t("if {A}, {B}, and {C}, then {D}", imp("A and B and C", "D"))
t("if {A}, {B}, or {C}, then {D}", imp("A or B or C", "D"))
t("if {A} and {B} or {C}, then {D}")
t("if {A}, then {B} if {C}", imp("A and C", "B"))
t("if {A}, then {B} and {C} if {D}")
t("if {A}, then {B}, and if {C}, then {D}", imp("A", "B") + " and " + imp("C", "D"))
t("if {A}, then {B}; if {C}, then {D}", imp("A", "B") + " and " + imp("C", "D"))
t("if {A}, then {B} if and only if {C}", imp("A", iff("B", "C")))
t("if {A}, then {B}, and {C} if {D}", imp("A", "B and " + imp("D", "C")))
t("if either {A} or {B}, then {C}", imp("A or B", "C"))
t("if both {A} and {B}, then {C}", imp("A and B", "C"))
t("if {A}, then either {B} or {C}", imp("A", "B or C"), imp("A", "B != C"))
t("if {A}, then both {B} and {C}", imp("A", "B and C"))
t("if {A} and if {B}, then {C}", imp("A and B", "C"))
t("if {A} or if {B}, then {C}", imp("A or B", "C"))
t("if {A}, then {B} or {C} if {D}", imp("A and D", "B or C"))
t("{A}, and if {B}, then {C}", "A and " + imp("B", "C"))
t("{A} and, if {B}, then {C}", "A and " + imp("B", "C"))
t("{A} and if {B}, then {C}", "A and " + imp("B", "C"))
t("if {A}, then {B} unless {C}", imp("A", "B or C"))
t("if {A}, then {B}, and hence {C}", imp("A", "B and C"))
t("whenever {A}, {B}", imp("A", "B"))
t("whenever {A} and {B}, {C}", imp("A and B", "C"))
t("whenever {A}, we have {B}", imp("A", "B"))
t("if {A}, then {B} whenever {C}", imp("A and C", "B"))
t("if {A}, then {B} only if {C}", imp("A and B", "C"))
t("{A}, or if {B}, then {C}", "A or " + imp("B", "C"))
# implications and equivalences
t("{A} implies {B}", imp("A", "B"))
t("{A} implies that {B}", imp("A", "B"))
t("{A} implies {B} and {C}", imp("A", "B and C"))
t("{A} and {B} imply {C}", imp("A and B", "C"))
t("{A} and {B} implies {C}")
t("{A} or {B} implies {C}")
for w in ("if and only if", "iff", "precisely when", "exactly when"):
    t("{A} " + w + " {B}", iff("A", "B"))
    t("{A} " + w + " {B} and {C}", iff("A", "B and C"))
    t("{A} " + w + " {B} or {C}", iff("A", "B or C"))
    t("{A} " + w + " {B}, and {C}", iff("A", "B") + " and C")
    t("{A} and {B} " + w + " {C}")
    t("{A}, and {B} " + w + " {C}", "A and " + iff("B", "C"))
    t("{A}, {B} " + w + " {C}", "A and " + iff("B", "C"))
    t("{A}, {B}, {C} " + w + " {D}")
    t("{A} or {B} " + w + " {C}")
    t("both {A} and {B} " + w + " {C}", iff("A and B", "C"))
    t("{A} and {B} hold " + w + " {C}", iff("A and B", "C"))
    t("{A} " + w + " {B} and {C} " + w + " {D}", iff("A", "B") + " and " + iff("C", "D"))
    t("{A} and {B} " + w + " {C} and {D}")
    t("either {A} or {B} " + w + " {C}", iff("A or B", "C"))
    t("{A} " + w + " {B} if {C}", imp("C", iff("A", "B")))
    t("{A} " + w + " both {B} and {C}", iff("A", "B and C"))
    t("{A} " + w + " either {B} or {C}", iff("A", "B or C"), iff("A", "B != C"))
    t("{A} " + w + " {B}, {C}, and {D}", iff("A", "B and C and D"))
    t("{A}, {B}, and {C} " + w + " {D}")
    t("{A} " + w + " {B} but {C}", iff("A", "B and C"))
# quantifiers
for w, W in (
    ("for all $x\\in S$", "for all $x\\in S$"),
    ("for every $x\\in S$", "for every $x\\in S$"),
    ("for every element $x$ of $S$", "for every element $x$ of $S$"),
):
    t("{P} " + w, ALL(P))
    t("{A} and {P} " + w, "A and " + ALL(P))
    t("{P} " + w + " and {A}", "A and " + ALL(P))
    t("{P} and {Q} " + w, ALL(f"{P} and {Q}"))
    t("{P} or {Q} " + w, ALL(f"{P} or {Q}"))
    t("{A} or {P} " + w, "A or " + ALL(P))
    t("{A}, and {P} " + w, "A and " + ALL(P))
    t("{P} " + w + ", and {A}", "A and " + ALL(P))
    t("{P} " + w + " and {Q} " + w, ALL(P) + " and " + ALL(Q))
    t("{P} " + w + " or {Q} " + w, ALL(P) + " or " + ALL(Q))
    t("{P} " + w + " or {A}", "A or " + ALL(P))
    t(W + ", {P} and {Q}", ALL(f"{P} and {Q}"))
    t(W + " we have {P} and {Q}", ALL(f"{P} and {Q}"))
    t(W + ", {P} or {Q}", ALL(f"{P} or {Q}"))
    t(W + " we have {P} or {Q}", ALL(f"{P} or {Q}"))
    t(W + " we have {P}, and {A}", ALL(P) + " and A", ALL(f"{P} and A"))
    # what stands in front of the first statement is about the later ones too, also where these begin with a phrase of their own
    for link in (", and ", ", so ", ", and hence ", ", but ", ", and moreover "):
        t("if {A}, then {B}" + link + W + " we have {P}", imp("A", "B and " + ALL(P)))
        t("whenever {A}, we have {B}" + link + W + " we have {P}", imp("A", "B and " + ALL(P)))
    t("if {A}, then {B}; " + W + " we have {P}", imp("A", "B and " + ALL(P)), imp("A", "B") + " and " + ALL(P))
    t(W + " we have {P} and {A}", ALL(f"{P} and A"), ALL(P) + " and A")
    t(W + " we have {P} if {A}", imp("A", ALL(P)))
    t(W + " we have {P} if {Q}", ALL(imp(Q, P)))
    t(W + ", if {Q}, then {P}", ALL(imp(Q, P)))
    t(W + " we have {P} if and only if {Q}", ALL(iff(P, Q)))
    t(W + " with {Q} we have {P}", ALL(imp(Q, P)))
    t("{P} " + w + " with {Q}", ALL(imp(Q, P)))
    t("{P} " + w + " such that {Q}", ALL(imp(Q, P)))
    t("{P} if and only if {Q} " + w, ALL(iff(P, Q)))
    t("{P} if {Q} " + w, ALL(imp(Q, P)))
    t("if {A}, then {P} " + w, imp("A", ALL(P)))
    t("if {P} " + w + ", then {A}", imp(ALL(P), "A"))
    t("if {A} and {P} " + w + ", then {B}", imp("A and " + ALL(P), "B"))
    t("if {P} " + w + " and {A}, then {B}", imp("A and " + ALL(P), "B"))
    t("if {P} and {Q} " + w + ", then {A}", imp(ALL(f"{P} and {Q}"), "A"))
    t("if {P} or {Q} " + w + ", then {A}", imp(ALL(f"{P} or {Q}"), "A"))
    t("if {A} or {P} " + w + ", then {B}", imp("A or " + ALL(P), "B"))
    t("{A} if {P} " + w, imp(ALL(P), "A"))
    t("{A} if {B} and {P} " + w, imp("B and " + ALL(P), "A"))
    t("{A} if {P} " + w + " and {B}", imp("B and " + ALL(P), "A"))
    t("{A} if and only if {P} " + w, iff("A", ALL(P)))
    t("{A} if and only if {B} and {P} " + w, iff("A", "B and " + ALL(P)))
    t("{A} if and only if {P} " + w + " and {B}", iff("A", "B and " + ALL(P)))
    t("{A} if and only if {P} and {Q} " + w, iff("A", ALL(f"{P} and {Q}")))
    t("{P} " + w + " if and only if {A}", iff("A", ALL(P)))
    t("{A} if and only if {B} or {P} " + w, iff("A", "B or " + ALL(P)))
    t("{A} if and only if {P} or {Q} " + w, iff("A", ALL(f"{P} or {Q}")))
    t("{A} and {P} " + w + " if and only if {B}")
    t("{P} " + w + " if {A}", imp("A", ALL(P)))
    t("{P} " + w + " whenever {A}", imp("A", ALL(P)))
    t("{A} whenever {P} " + w, imp(ALL(P), "A"))
    t("{P} " + w + " unless {A}", "A or " + ALL(P))
    t("{A} unless {P} " + w, "A or " + ALL(P))
    t("{A} only if {P} " + w, imp("A", ALL(P)))
    t("{P} " + w + " only if {A}", imp(ALL(P), "A"))
    t("{A} and " + w + " we have {P}", "A and " + ALL(P))
    t("{A}, and " + w + " we have {P}", "A and " + ALL(P))
    t("{A} if and only if " + w + " we have {P}", iff("A", ALL(P)))
    t("{A} if and only if " + w + " we have {P} and {Q}", iff("A", ALL(f"{P} and {Q}")))
    t("{A} if and only if " + w + " we have {P} and {B}")
    t("{A}, {B}, and {P} " + w, "A and B and " + ALL(P))
    t("if {A}, {B}, and {P} " + w + ", then {C}", imp("A and B and " + ALL(P), "C"))
    t("{A} and {B} and {P} " + w, "A and B and " + ALL(P))
    t("{A} and {P} and {Q} " + w, "A and " + ALL(f"{P} and {Q}"))
    t("if {A} and {P} and {Q} " + w + ", then {B}", imp("A and " + ALL(f"{P} and {Q}"), "B"))
t("{P} for some $x\\in S$", EX(P))
t("{A} and {P} for some $x\\in S$", "A and " + EX(P))
t("{P} and {Q} for some $x\\in S$", EX(f"{P} and {Q}"))
t("{P} or {Q} for some $x\\in S$", EX(f"{P} or {Q}"))
t("{A} or {P} for some $x\\in S$", "A or " + EX(P))
t("{P} for some $x\\in S$ and {A}", "A and " + EX(P))
t("if {P} for some $x\\in S$, then {A}", imp(EX(P), "A"))
t("{A} if {P} for some $x\\in S$", imp(EX(P), "A"))
t("{A} if and only if {P} for some $x\\in S$", iff("A", EX(P)))
t("{A} if and only if {B} or {P} for some $x\\in S$", iff("A", "B or " + EX(P)))
t("if {A} or {P} for some $x\\in S$, then {B}", imp("A or " + EX(P), "B"))
for w in ("with", "such that"):
    t("there is $x\\in S$ " + w + " {P}", EX(P))
    t("there is $x\\in S$ " + w + " {P} and {Q}", EX(f"{P} and {Q}"))
    t("there is $x\\in S$ " + w + " {P} or {Q}", EX(f"{P} or {Q}"))
    t("there is $x\\in S$ " + w + " {P}, and {A}", EX(P) + " and A")
    t("there is no $x\\in S$ " + w + " {P}", f"not {EX(P)}")
    t("there is no $x\\in S$ " + w + " {P} and {Q}", f"not {EX(P + ' and ' + Q)}")
    t("there is no $x\\in S$ " + w + " {P} or {Q}", f"not {EX(P + ' or ' + Q)}")
    t("if there is $x\\in S$ " + w + " {P}, then {A}", imp(EX(P), "A"))
    t("{A} and there is $x\\in S$ " + w + " {P}", "A and " + EX(P))
    t("{A} if there is $x\\in S$ " + w + " {P}", imp(EX(P), "A"))
    t("{A} if and only if there is $x\\in S$ " + w + " {P}", iff("A", EX(P)))
    t("{A} if and only if there is $x\\in S$ " + w + " {P} and {Q}", iff("A", EX(f"{P} and {Q}")))
    t("{A} or there is $x\\in S$ " + w + " {P}", "A or " + EX(P))
    t("there is $x\\in S$ " + w + " {P} if {A}", imp("A", EX(P)), EX(imp("A", P)))
    t("there is $x\\in S$ " + w + " {P} if and only if {A}", iff("A", EX(P)))
    t("there is $x\\in S$ " + w + " {P}, if {A}", imp("A", EX(P)))
# a condition or a link after `such that`
X = "there is $x\\in S$ such that "
t(X + "if {P}, then {Q}", EX(imp(P, Q)))
t(X + "if {A}, then {P}", EX(imp("A", P)))
t(X + "if {P}, then {A}", EX(imp(P, "A")))
t(X + "{P} implies {Q}", EX(imp(P, Q)))
t(X + "{P} implies {A}", EX(imp(P, "A")))
t(X + "{A} implies {P}", EX(imp("A", P)))
t(X + "{P} if {Q}", EX(imp(Q, P)))
t(X + "{P} only if {Q}", EX(imp(P, Q)))
t(X + "{P} unless {Q}", EX(f"{P} or {Q}"))
t(X + "{P} if and only if {Q}", EX(iff(P, Q)))
t(X + "if {P}, then {A} and {B}", EX(imp(P, "A and B")))
# `any` in a condition may mean one or all
for w in ("if", "whenever", "unless", "only if", "if and only if"):
    t("{A} " + w + " {P} for any $x\\in S$")
t("if {P} for any $x\\in S$, then {A}")
t("if for any $x\\in S$ we have {P}, then {A}")
t("if any $x\\in S$ satisfies {P}, then {A}")
t("whenever {P} for any $x\\in S$, {A}")
t("{P} for any $x\\in S$", ALL(P))
t("if {A}, then {P} for any $x\\in S$", imp("A", ALL(P)))
t("for any $x\\in S$ we have {P}", ALL(P))
t("any $x\\in S$ satisfies {P}", ALL(P))
t("{P} for any $x\\in S$ if and only if {A}", iff("A", ALL(P)))
t("{A} and {P} for any $x\\in S$", "A and " + ALL(P))
t("every $x\\in S$ satisfies {P}", ALL(P))
t("no $x\\in S$ satisfies {P}", f"not {EX(P)}")
t("every $x\\in S$ with {Q} satisfies {P}", ALL(imp(Q, P)))
t("some $x\\in S$ satisfies {P}", EX(P))
t("if $x\\in S$, then {P}", ALL(P))
t("if $x\\in S$ and {Q}, then {P}", ALL(imp(Q, P)))
t("{P} whenever $x\\in S$", ALL(P))
t("{P} whenever $x\\in S$ and {Q}", ALL(imp(Q, P)))
t("{P} if $x\\in S$", ALL(P))
t("{P} for $x\\in S$", ALL(P))
t("{P} and {Q} for $x\\in S$", ALL(f"{P} and {Q}"))
t("{A} and {P} for $x\\in S$", "A and " + ALL(P))
t("{P} whenever $x\\in S$ and {A}", ALL(imp("A", P)))
t("{A} and {P} whenever $x\\in S$", "A and " + ALL(P))
t("{P} whenever $x\\in S$, and {A}", "A and " + ALL(P))
t("if {A}, then {P} whenever $x\\in S$", imp("A", ALL(P)))
t("if {P} whenever $x\\in S$, then {A}", imp(ALL(P), "A"))
t("{A} if {P} whenever $x\\in S$", imp(ALL(P), "A"))
t("{A} if and only if {P} whenever $x\\in S$", iff("A", ALL(P)))
t("{P} and {Q} whenever $x\\in S$", ALL(f"{P} and {Q}"))
t("for $x\\in S$ we have {P}", ALL(P))
t("for $x\\in S$ with {Q} we have {P}", ALL(imp(Q, P)))
t("for $x\\in S$, {P} and {Q}", ALL(f"{P} and {Q}"))
t("if {A}, then for all $x\\in S$ we have {P}", imp("A", ALL(P)))
t("if {A}, then for all $x\\in S$ we have {P} and {Q}", imp("A", ALL(f"{P} and {Q}")))
t("if {A}, then there is $x\\in S$ with {P}", imp("A", EX(P)))
t("for all $x\\in S$, {P} implies {Q}", ALL(imp(P, Q)))
t("{A} implies {P} for all $x\\in S$", imp("A", ALL(P)))
# implications beside other links; `that` in front of each statement
t("{A} implies {B} if and only if {C}")
t("{A} implies {B} if {C}", imp("A and C", "B"))
t("{A} implies {B} and {C} if {D}")
t("{A} implies {B} only if {C}")
t("{A} if and only if {B} if and only if {C}")
t("{A} if {B} implies {C}", imp(imp("B", "C"), "A"))
t("{A} only if {B} implies {C}", imp("A", imp("B", "C")))
for w1, w2 in (
    ("if", "if and only if"),
    ("if", "only if"),
    ("only if", "if"),
    ("if and only if", "if"),
    ("if and only if", "only if"),
    ("unless", "if"),
    ("if", "unless"),
):
    t("{A} " + w1 + " {B} and {C} " + w2 + " {D}")
t("{A} if and only if {B} implies {C}", iff("A", imp("B", "C")))
t("{A} if and only if {B} and {C} imply {D}", iff("A", imp("B and C", "D")))
S = ("suppose",)
t("{A} and that {B} if {C}", "A and " + imp("C", "B"), only=S)
t("{A} and that {B} if and only if {C}", "A and " + iff("B", "C"), only=S)
t("{A} if {B} and that {C}", imp("B", "A") + " and C", only=S)
t("{A}, that {B}, and that {C} if {D}", "A and B and " + imp("D", "C"), only=S)
t("if {A}, then {B} and that {C}", imp("A", "B") + " and C", only=S)
t("{A} and {B} and that {C} whenever {D}", "A and B and " + imp("D", "C"), only=S)
t("{P} for all $x\\in S$ and that {A}", ALL(P) + " and A", only=S)
t("{A} and that {P} and {Q} for all $x\\in S$", "A and " + ALL(f"{P} and {Q}"), only=S)
t("{A} or {B} and that {C}", "(A or B) and C", only=S)
t("if {A}, then we have that {B} and that {C}", imp("A", "B and C"), only=("claim", "suppose"))
t("we have that {A} and that {B} if {C}", "A and " + imp("C", "B"), only=("claim",))


# ---- the value of a reading in a model
PROPS = {
    (1, "<", "l"): "A",
    (2, "<", "l"): "B",
    (3, "<", "l"): "C",
    (4, "<", "l"): "D",
    (5, "<", "l"): "E",
    (0, "<", "l"): "A",
    (0, "<", "r"): "B",
    (0, "\\le", "l"): "C",
    (0, "\\le", "r"): "D",
}
FUNS = {(6, "<", "l"): "P", (7, "<", "l"): "Q", (0, "<", "l"): "P", (0, "<", "r"): "Q"}
U = (0, 1)


def ev(f, env, m):
    k = f[0]
    if k == "true":
        return True
    if k == "not":
        return not ev(f[1], env, m)
    if k == "and":
        return ev(f[1], env, m) and ev(f[2], env, m)
    if k == "or":
        return ev(f[1], env, m) or ev(f[2], env, m)
    if k == "imp":
        return not ev(f[1], env, m) or ev(f[2], env, m)
    if k == "iff":
        return ev(f[1], env, m) == ev(f[2], env, m)
    if k in ("\\forall", "\\exists"):
        _, v, ty, h, b = f
        whole = b if h is None else (("imp", h, b) if k == "\\forall" else ("and", h, b))
        if "Prop" in ty or "\\to" in ty:
            return ev(whole, {**env, v: "S" if "Prop" in ty else "f"}, m)
        vals = (ev(whole, {**env, v: u}, m) for u in U)
        return all(vals) if k == "\\forall" else any(vals)
    if k == "holds":
        l = f[1]
        if l[0] == "app" and env.get(l[1]) == "S" and l[2][0] == "var":
            return env[l[2][1]] in m["S"]
        raise Bad("holds " + str(l))
    if k == "rel":
        _, r, x, y = f
        side, n, o = ("l", x, y) if x[0] == "lit" else ("r", y, x)
        if n[0] != "lit":
            raise Bad("rel " + str(f))
        if n[1] == 5 and r == "<" and side == "l":
            return m["E"]
        if o[0] == "var":
            key = PROPS.get((n[1], r, side))
            if key is None:
                raise Bad("atom " + str(f))
            return m[key]
        if o[0] == "app" and env.get(o[1]) == "f":
            key = FUNS.get((n[1], r, side))
            arg = env[o[2][1]] if o[2][0] == "var" else None
            if key is None or arg not in U:
                raise Bad("atom " + str(f))
            return m[key][arg]
        raise Bad("rel " + str(f))
    raise Bad(k)


# ---- the sentences
def variants(pat, atoms):
    names = sorted(set(re.findall(r"\{([A-DPQ])\}", pat)))
    for mask in itertools.product((0, 1), repeat=len(names)):
        ch = dict(zip(names, mask))
        yield re.sub(r"\{([A-DPQ])\}", lambda m: atoms[m.group(1)][ch[m.group(1)]], pat)


cap = lambda s: s if s.startswith("$") else s[0].upper() + s[1:]
CTX = "Let $a$, $b$, $c$, $d$, and $e$ be real numbers, let $S\\subseteq\\mathbb{R}$, and let $f\\colon\\mathbb{R}\\to\\mathbb{R}$ be a function. "


def place(pos, s):
    if pos == "claim":
        return CTX + "Then " + s + "."
    if pos == "suppose":
        return CTX + "Suppose that " + s + ". Then $a+b+c+d+e" + ("+f(1)" if "$x" in s or "x\\in" in s else "") + ">5$."
    if pos == "if":
        return CTX + "If " + s + ", then $e>5$."
    if pos == "iff":
        return CTX + "Then $e>5$ if and only if " + s + "."
    if pos == "exists":
        return CTX + "Then there is a real number $y$ such that " + s + "."


FRONT = re.compile(r"\b(if|iff|whenever|when|unless|provided|then|precisely|exactly)\b|;")
LIST = re.compile(r"^(?:\{[A-DPQ]\}, )+(?:and |or )?\{[A-DPQ]\}")


def fits(pos, pat):
    if pos in ("if", "iff") and FRONT.search(pat):
        return False
    if pos == "iff" and "," in pat and not (LIST.match(pat) and pat.count(",") >= 2):
        return False
    return True


def wanted(pos, m):  # the meaning of the whole theorem from the meaning of the sentence
    return {"claim": m, "suppose": imp(m, "E"), "if": imp(m, "E"), "iff": iff("E", m), "exists": m}[pos]


def models(names):
    ps = [n for n in "ABCDE" if n in names]
    for vals in itertools.product((False, True), repeat=len(ps)):
        base = dict(A=False, B=False, C=False, D=False, E=False)
        base.update(zip(ps, vals))
        if not names & set("PQS"):
            yield {**base, "S": (), "P": (False, False), "Q": (False, False)}
            continue
        for S in ((), (0,), (0, 1)):
            for p in itertools.product((False, True), repeat=2):
                for q in itertools.product((False, True), repeat=2) if "Q" in names else ((False, False),):
                    yield {**base, "S": S, "P": p, "Q": q}


def sentences():
    """(the pattern of the sentence, the theorem, the meanings of the theorem)"""
    seen = set()
    for atoms in (ATOMS, NATURAL):
        for pat, ms, only in T:
            for pos in ("claim", "suppose", "if", "iff", "exists"):
                if not fits(pos, pat) or (only and pos not in only):
                    continue
                for s in variants(pat, atoms):
                    text = place(pos, s)
                    if text not in seen:
                        seen.add(text)
                        yield pat, text, [wanted(pos, m) for m in ms]


def judge(pat, meanings, claims):
    try:
        fs = [Parser(c).whole() for c in claims]
        names = set(re.findall(r"\{([A-DPQ])\}", pat)) | {"E"} | ({"S"} if "$x" in pat else set())
        tab = [(m, all(ev(f, {}, m) for f in fs)) for m in models(names)]
    except Bad:
        return "odd"
    names = {"__builtins__": {"all": all, "any": any, "bool": bool}}
    for w in meanings:
        c = compile(w, "<meaning>", "eval")
        if all(bool(eval(c, {**names, **m})) == v for m, v in tab):
            return "right"
    return "wrong" if meanings else "guess"


def judged(read, cases):
    """The kind of each sentence, given as `sentences` has them; the meanings `None`: the test does not know them."""
    known = [c for c in cases if c[2] is not None]
    yield from (("skipped", text[len(CTX) :], []) for _, text, ms in cases if ms is None)
    for (pat, text, ms), r in zip(known, read([c[1] for c in known])):
        yield (judge(pat, ms, r["claims"]) if r["read"] else "unread"), text[len(CTX) :], r["claims"]


def test(read, part=slice(None)):
    yield from judged(read, list(sentences())[part])
