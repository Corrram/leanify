"""Three or four statements with every word and every comma between them: the reading groups them as the words say, or the sentence is refused.

The sentences are generated, and so is their meaning, by the rules of docs/writing.md, "Statements made of statements":

* what a comma joins is joined more loosely than what stands without one: `$A$, or $B$ and $C$`;
* `if` and `if and only if` are about the statements on their two sides up to a comma, and behind a comma about all before it;
* `either` goes up to its `or`: `either $A$ and $B$ or $C$`;
* `, so` and `, and hence` draw a consequence from all that stands before them. A condition and an alternative of an assumption draw none:
  `if $A$ and hence $B$, then $C$` would assume `B`, and has to be refused.

Where the words leave two groupings open (`$A$ and $B$ or $C$`, `$A$ if $B$, or $C$`), a reading is a guess, and an error. The readings are evaluated
for all truth values of the statements, as in the test `connectives`."""

import itertools

from .connectives import ATOMS, CTX, iff, imp, judge, place

# the words between two statements: how they are written, what they say, whether a comma stands before them
JOINTS = [
    (" and ", "and", False),
    (" or ", "or", False),
    (" and hence ", "so", False),
    (" if ", "if", False),
    (" if and only if ", "iff", False),
    (", and ", "and", True),
    (", or ", "or", True),
    (", and hence ", "so", True),
    (", so ", "so", True),
    (", if ", "if", True),
    (", if and only if ", "iff", True),
]
conj = lambda xs: "(" + " and ".join(xs) + ")"
disj = lambda xs: "(" + " or ".join(xs) + ")"


class Open(Exception):
    """The words leave more than one grouping open, or the sentence says something that no reading may assume."""


class Unsure(Exception):
    """The rules do not say how a reader takes the sentence: it is not tested."""


def joined(xs, ops):
    """Statements joined by `and` alone or by `or` alone."""
    kinds = {"and" if o == "so" else o for o in ops}
    if len(kinds) > 1:
        raise Open
    return xs[0] if not ops else (conj if kinds == {"and"} else disj)(xs)


def block(xs, js, inner=False):
    """The meaning of statements without a comma between them (`inner`: they are a condition, or a side of `if and only if`)."""
    ops = [o for _, o, _ in js]
    links = [i for i, o in enumerate(ops) if o in ("if", "iff")]
    if not links:
        return joined(xs, ops)
    if len(links) == 2:
        i, j = links
        if j == i + 1:
            # `A if and only if B if C`: under the condition `C`; `A if B if C` and `A if B if and only if C`: open
            if (ops[i], ops[j]) != ("iff", "if") or i > 0:
                raise Open
            return imp(joined(xs[j + 1 :], ops[j + 1 :]), iff(xs[0], xs[1]))
        # `A if and only if B or C if D`: a condition behind `or` is one of both
        if (ops[i], ops[j]) == ("iff", "if") and i == 0 and set(ops[i + 1 : j]) == {"or"}:
            return imp(joined(xs[j + 1 :], ops[j + 1 :]), block(xs[: j + 1], js[:j]))
        # `A if B and C if D`: two statements
        if j == i + 2 and i == 0 and ops[i] == ops[j] and ops[i + 1] == "and":
            return conj([block(xs[:2], js[:1]), block(xs[2:], js[2:])])
        raise Open
    if len(links) > 2:
        raise Open
    (i,) = links
    l, r = ops[:i], ops[i + 1 :]
    if "so" in r:
        raise Open
    if ops[i] == "if":
        if "and" in l or "so" in l:
            raise Open
        return imp(joined(xs[i + 1 :], r), joined(xs[: i + 1], l))
    if set(l) <= {"and", "so"} and not (l and (r or inner)):
        # `A and B if and only if C`: two claims (docs/writing.md)
        return conj(xs[:i] + [iff(xs[i], joined(xs[i + 1 :], r))])
    raise Open


def whole(xs, js):
    """The meaning of statements with commas between some of them: what stands behind the last comma is joined to all before it."""
    cuts = [i for i, (_, _, c) in enumerate(js) if c]
    if not cuts:
        return block(xs, js)
    i = cuts[-1]
    op = js[i][1]
    kinds = [js[k][1] for k in cuts]
    if op in ("if", "iff"):
        # behind a comma: about all before it. `A, so B, if and only if C`: of both, or of `B`
        if any(o == "so" for _, o, _ in js[i + 1 :]) or op == "iff" and any(o == "so" for _, o, _ in js[:i]):
            raise Open
        r = block(xs[i + 1 :], js[i + 1 :], True)
        l = whole(xs[: i + 1], js[:i])
        return imp(r, l) if op == "if" else iff(l, r)
    r = block(xs[i + 1 :], js[i + 1 :])
    if op == "so":
        return conj([whole(xs[: i + 1], js[:i]), r])
    linked = lambda k: any(o in ("if", "iff") for _, o, c in js[(cuts[cuts.index(k) - 1] + 1 if cuts.index(k) else 0) : k])
    if op == "and":
        # `A, if B, and C`: `C` may be one more condition; `A, or B, and C`: two groupings
        since = kinds[len(kinds) - kinds[::-1].index("so") :] if "so" in kinds else kinds
        if set(since) - {"and"}:
            raise Open
        return conj([whole(xs[: i + 1], js[:i]), r])
    if set(kinds) != {"or"}:
        raise Open
    # `A if B, or C`: `C` may be one more condition. `A, or B if and only if C`: of both, or of `B`
    if any(linked(k) for k in cuts) and not any(o in ("if", "iff") for _, o, _ in js[i + 1 :]) or any(o == "iff" for _, o, _ in js[i + 1 :]):
        raise Open
    return disj([whole(xs[: i + 1], js[:i]), r])


def meaning(xs, js, either):
    """The meaning of the sentence, where `either` stands before the statement with this number (or nowhere)."""
    if either is None:
        return whole(xs, js)
    k = next(i for i in range(either, len(js)) if js[i][1] == "or")
    if any(o != "and" and o != "so" for _, o, _ in js[either:k]):
        raise Open
    first = conj(xs[either : k + 1])
    if js[k][2]:
        end = next((i for i in range(k + 1, len(js)) if js[i][2]), len(js))
        second = block(xs[k + 1 : end + 1], js[k + 1 : end])
    else:
        end = k + 1
        while end < len(js) and js[end][1:] == ("or", False):
            end += 1
        if end < len(js) and js[end][1:] == ("and", False) or end < len(js) and js[end][1:] == ("so", False):
            raise Open
        second = disj(xs[k + 1 : end + 1])
    if any(o == "or" for _, o, _ in js[end:]):
        raise Unsure
    return whole(xs[:either] + [disj([first, second])] + xs[end + 1 :], js[:either] + js[end:])


def sentence(names, js, either):
    out = ""
    for i, n in enumerate(names):
        out += ("either " if either == i else "") + "{" + n + "}" + (js[i][0] if i < len(js) else "")
    return out


def expected(pos, xs, js, either):
    """The meanings of the theorem with the sentence as a claim, as an assumption, or as its condition (`E`: what it claims else)."""
    m = meaning(xs, js, either)
    if pos == "claim":
        return [m]
    drawn = [i for i, (_, o, _) in enumerate(js) if o == "so"]
    if not drawn:
        return [imp(m, "E")]
    if pos == "if" or either is not None or any(o not in ("and", "so") for _, o, _ in js):
        raise Open
    # `Suppose that A, and hence B`: the assumption `A`, and the claim `B`, which may leave out an assumption that names none of its letters
    given, more = conj(xs[: drawn[0] + 1]), xs[drawn[0] + 1 :]
    return [imp(given, conj(more + ["E"])), conj(more + [imp(given, "E")])]


def sentences():
    """(the place of the sentence, its pattern, the theorem, its meanings; none: it has to be refused)"""
    seen = set()
    for n in (3, 4):
        names = "ABCD"[:n]
        for js in itertools.product(JOINTS, repeat=n - 1):
            js = list(js)
            for either in [None] + [i for i in range(n - 1) if any(o == "or" for _, o, _ in js[i:])]:
                pat = sentence(names, js, either)
                for pos in ("claim", "suppose", "if"):
                    if pos == "if" and any(o in ("if", "iff") for _, o, _ in js):
                        continue
                    try:
                        ms = expected(pos, list(names), js, either)
                    except Open:
                        ms = []
                    except Unsure:
                        continue
                    for style in ((0,) * n, (1,) * n, (0, 1, 0, 1)[:n], (1, 0, 0, 1)[:n]) if n == 3 else ((0,) * n, (0, 1, 1, 0)):
                        s = pat
                        for name, k in zip(names, style):
                            s = s.replace("{" + name + "}", ATOMS[name][k])
                        text = place(pos, s)
                        if text not in seen:
                            seen.add(text)
                            yield pos, pat, text, ms


def test(read, every=1):
    cases = list(sentences())[::every]
    for (pos, pat, text, ms), r in zip(cases, read([c[2] for c in cases])):
        yield (judge(pat, ms, r["claims"]) if r["read"] else "unread"), text[len(CTX) :], r["claims"]
