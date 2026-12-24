"""A parser of the readings that `leanify check --claims` prints, for tests that evaluate them in small models.

A formula is a tuple: `("\\\\forall", letter, type, condition, body)`, the same with `\\\\exists`, `iff`, `imp`, `and`, `or`, `not`,
`true`, `("rel", sign, left, right)`, `("num", set, term)` (the term lies in the set of numbers), `("holds", term)`; a term is
`("lit", n)`, `("var", letter)`, `("app", function, argument)`, `("op", sign, left, right)`, `("abs", term)`, `("pow", base, n)`.
A reading with anything else raises `Bad`: the test then says so (`odd`) and does not judge it."""

import re

TOK = re.compile(
    r"\\text\{ with \}|\\mathbb\{[A-Z]\}|\\mathrm\{Prop\}|\\[A-Za-z]+|\\,|,\\ |\d+(?:\.\d+)?|[A-Za-z]|[<=()\-+,{}^_\[\]:]|\s+"
)


class Bad(Exception):
    pass


def tokens(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            raise Bad("token at " + s[i : i + 20])
        if m.group().strip():
            out.append(m.group())
        i = m.end()
    return out


class Parser:
    def __init__(self, s):
        self.t = tokens(s)
        self.i = 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def take(self, x=None):
        y = self.peek()
        if y is None or (x is not None and y != x):
            raise Bad("expected %s, found %s: " % (x, y) + " ".join(self.t[max(0, self.i - 6) : self.i + 6]))
        self.i += 1
        return y

    def whole(self):
        f = self.formula()
        if self.peek() is not None:
            raise Bad("rest " + " ".join(self.t[self.i : self.i + 8]))
        return f

    def formula(self):
        if self.peek() in ("\\forall", "\\exists"):
            q = self.take()
            v = self.take()
            ty = []
            if self.peek() == "\\in":
                self.take()
                while self.peek() not in (",\\ ", "\\text{ with }"):
                    ty.append(self.take())
            h = None
            if self.peek() == "\\text{ with }":
                self.take()
                h = self.disj()
            self.take(",\\ ")
            b = self.formula()
            return (q, v, " ".join(ty), h, b)
        l = self.impl()
        if self.peek() == "\\Leftrightarrow":
            self.take()
            return ("iff", l, self.formula() if self.peek() in ("\\forall", "\\exists") else self.impl())
        return l

    def impl(self):
        l = self.disj()
        if self.peek() == "\\Rightarrow":
            self.take()
            return ("imp", l, self.formula() if self.peek() in ("\\forall", "\\exists") else self.impl())
        return l

    def disj(self):
        l = self.conj()
        if self.peek() == "\\lor":
            self.take()
            return ("or", l, self.disj())
        return l

    def conj(self):
        l = self.atom()
        if self.peek() == "\\land":
            self.take()
            return ("and", l, self.conj())
        return l

    def atom(self):
        p = self.peek()
        if p == "\\neg":
            self.take()
            return ("not", self.atom())
        if p == "\\top":
            self.take()
            return ("true",)
        if p == "\\bot":
            self.take()
            return ("not", ("true",))
        if p == "(":
            i = self.i
            try:
                self.take()
                f = self.formula()
                self.take(")")
                if self.peek() in ("<", "\\le", "=", "\\in", "+", "-", "\\,", "^"):
                    raise Bad("term")
                return f
            except Bad:
                self.i = i
        l = self.sum()
        if self.peek() in ("<", "\\le", "="):
            r = self.take()
            return ("rel", r, l, self.sum())
        if self.peek() == "\\in":
            self.take()
            s = self.take()
            if s not in ("\\mathbb{Z}", "\\mathbb{N}", "\\mathbb{R}"):
                raise Bad("set " + s)
            return ("num", s, l)
        return ("holds", l)

    def sum(self):
        l = self.term()
        while self.peek() in ("+", "-"):
            o = self.take()
            l = ("op", o, l, self.term())
        return l

    def term(self):
        l = self.factor()
        while self.peek() == "\\,":
            self.take()
            l = ("op", "*", l, self.factor())
        return l

    def factor(self):
        x = self.take()
        if x == "-":
            return ("op", "-", ("lit", 0), self.factor())
        if x == "(":
            y = self.sum()
            self.take(")")
        elif x == "{":
            y = self.sum()
            self.take("}")
        elif x == "\\lvert":
            y = ("abs", self.sum())
            self.take("\\rvert")
        elif re.fullmatch(r"\d+", x):
            y = ("lit", int(x))
        elif re.fullmatch(r"[A-Za-z]", x):
            y = ("var", x)
            if self.peek() == "(":
                self.take()
                z = self.sum()
                self.take(")")
                y = ("app", x, z)
        else:
            raise Bad("term " + x)
        if self.peek() == "^":
            self.take()
            self.take("{")
            n = self.sum()
            self.take("}")
            y = ("pow", y, n)
        return y
