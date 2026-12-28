#!/usr/bin/env python3
"""Conditions that have no effect on a reading: one of them may have got lost.

    python scripts/check_effects.py [--checker EXE] [--jobs N] [--every K] [--json FILE] [ARTICLE.tex...]

Every relation of a formula (`$x>1$`) is changed, its number (`$x>2$`) and its sign (`$x\\ge1$`), and the text is read again. If each of
these texts that Leanify reads has the same claims and the same definitions as the text itself, the relation has no effect, and it is
printed. Without an article the texts are those of tests/wordings.txt; of an article every relation is changed, one after the other.

A relation without an effect is no error by itself. docs/writing.md names the conditions that a claim leaves out: those that name none of its
letters. A range that says nothing new (`$x>0$ and $x>1$`) has an effect here, because its text changes the reading. So this is a list to
be read, after a change of the grammar and for one's own article. What stands in the reading, but at the wrong place, is not found."""

import argparse
import json
import os
import re
import sys
import time

from wordings import checker, pairs

RELATION = re.compile(r"\\(?:leqslant|geqslant|leq|geq|le|ge|neq|ne|lt|gt)(?![a-zA-Z])|[<>=]")
OTHER = {"<": r"\le ", ">": r"\ge ", "=": r"\ne ", r"\lt": r"\le ", r"\gt": r"\ge ", r"\ne": "=", r"\neq": "="}
OTHER |= {r"\le": "<", r"\leq": "<", r"\leqslant": "<", r"\ge": ">", r"\geq": ">", r"\geqslant": ">"}
FORMULA = re.compile(r"(?<!\\)\$([^$]+)\$|\\\[(.*?)\\\]", re.S)
STEP = re.compile(r"\\(?:[a-zA-Z]+|.)", re.S)


def relations(formula):
    """The places of the relations that stand outside of all brackets of a formula."""
    depth, i, out = 0, 0, []
    while i < len(formula):
        if formula.startswith(("\\{", "\\}"), i):
            depth += 1 if formula[i + 1] == "{" else -1
            i += 2
            continue
        depth += (formula[i] in "{(") - (formula[i] in "})")
        found = RELATION.match(formula, i) if depth <= 0 else None
        if found:
            out.append(found.span())
        step = found or STEP.match(formula, i)
        i = step.end() if step else i + 1
    return out


def changed(text):
    """For each relation: the piece of the formula that it is in, and the texts with another number or another sign there."""
    for m in FORMULA.finditer(text):
        at, formula = (m.start(1), m[1]) if m[1] is not None else (m.start(2), m[2])
        spans = relations(formula)
        for n, (start, end) in enumerate(spans):
            before = spans[n - 1][1] if n else 0
            behind = spans[n + 1][0] if n + 1 < len(spans) else len(formula)
            others = []
            for low, high in ((end, behind), (before, start)):
                part = formula[low:high]
                numbers = [d for d in re.finditer(r"\d+", part) if not re.search(r"[_^]\{?$", part[: d.start()])]
                if numbers:
                    d = numbers[-1]
                    others.append((low + d.start(), low + d.end(), str(int(d[0]) + 1)))
                    break
            others.append((start, end, OTHER[formula[start:end]]))
            yield formula[before:behind].strip(), [text[: at + a] + new + text[at + b :] for a, b, new in others]


def reading(report):
    return report["claims"], [json.dumps(d, sort_keys=True) for d in report["definitions"]]


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("articles", nargs="*", metavar="ARTICLE.tex")
    parser.add_argument("--checker", default=checker.CHECKER)
    parser.add_argument("--jobs", type=int)
    parser.add_argument("--every", type=int, default=1, metavar="K", help="only every K-th text of tests/wordings.txt")
    parser.add_argument("--json", metavar="FILE", help="write what has no effect to this file too")
    args = parser.parse_args()
    if args.articles:
        texts = {}
        for path in args.articles:
            with open(path, encoding="utf-8") as f:
                texts[os.path.basename(path)] = f.read()
        checker.article = lambda text: text
    else:
        said = [(f"line {n}", t) for n, a, sign, b in pairs.blocks() for t in ([a] if sign == "!" else [a, b])]
        texts = dict(said[:: args.every])
    runs, places = [], []
    for name, text in texts.items():
        runs.append(text)
        places.append((name, None))
        for k, (part, others) in enumerate(changed(text)):
            runs += others
            places += [(name, (k, part))] * len(others)
    began = time.time()
    reports = checker.run(args.checker, runs, None, args.jobs)
    own, seen = {}, {}
    for (name, relation), report in zip(places, reports):
        if relation is None:
            own[name] = report
        else:
            seen.setdefault((name, relation), []).append(report)
    judged, idle = 0, []
    for (name, (_, part)), others in seen.items():
        # (of an article some sentences may be unread: its claims are compared all the same)
        if not (own[name]["read"] or args.articles) or not any(reading(own[name])):
            continue
        read = [r for r in others if not r["broken"] and (r["read"] or args.articles)]
        judged += bool(read)
        if read and all(reading(r) == reading(own[name]) for r in read):
            idle.append({"text": name, "relation": part, "source": "" if args.articles else texts[name]})
    for one in idle:
        print(f"{one['text']}: ${one['relation']}$ has no effect  {one['source']}".replace("\n", " ").rstrip())
    print(f"{judged} relations judged in {len(texts)} texts, {len(idle)} without an effect ({time.time() - began:.0f} s)")
    if args.json:
        with open(args.json, "w", encoding="utf-8", newline="\n") as f:
            json.dump(idle, f, ensure_ascii=False, indent=1)


if __name__ == "__main__":
    main()
