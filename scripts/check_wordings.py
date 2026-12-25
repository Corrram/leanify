#!/usr/bin/env python3
"""Generated sentences whose meaning is known: the tests of the wordings that Leanify reads.

    python scripts/check_wordings.py [--checker EXE] [--jobs N] [--sample N] [--update] [TEST...]

The tests are modules of scripts/wordings:

    pairs         the wordings of docs/writing.md, against their plain forms (tests/wordings.txt)
    connectives   statements made of statements: the readings are evaluated in small models
    phrases       noun phrases as subjects: the readings are evaluated in small models
    quantifiers   quantifier phrases, against their plain forms
    properties    properties of functions and sequences on their domains, against the plain forms
    hypotheses    a further hypothesis of a statement is in its reading
    words         a word exchanged in a statement changes its reading
    context       the reading is the same after a sentence of the running text that is not read, and after a theorem that defines its letters
    sequence      two statements in one theorem that use the same letters: the second one says what it says alone
    nested        a quantifier phrase that names a letter in force (`for all integers $n>N$`) introduces its own letter alone
    links         words that link statements: openings of sentences, reasons and consequences, restatements with `that is`
    introductions an object is the same object in every way to introduce it (`Let $x\\in D$.`, `If $x\\in D$, then …`, `every vector $x$ in …`)

A sentence is `right` or `unread` (Leanify does not read it, and says so); anything else is an error, which is printed with the
reading. With `--sample N` each test takes every N-th of its sentences. tests/wordings-counts.json records how many of them are
`right`: fewer are an error too. `--update` writes the numbers."""

import argparse
import collections
import importlib
import json
import os
import sys
import time

from wordings.checker import CHECKER, ROOT, run

TESTS = [
    "pairs",
    "connectives",
    "phrases",
    "quantifiers",
    "properties",
    "hypotheses",
    "words",
    "context",
    "sequence",
    "nested",
    "links",
    "introductions",
]
COUNTS = os.path.join(ROOT, "tests", "wordings-counts.json")
SHOWN = 20  # errors printed for each test


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("tests", nargs="*", metavar="TEST", help="all tests without a name")
    ap.add_argument("--checker", default=CHECKER, help="the program leanify")
    ap.add_argument("--jobs", type=int, help="how many checkers run side by side")
    ap.add_argument("--sample", type=int, default=1, metavar="N", help="every N-th sentence")
    ap.add_argument("--update", action="store_true", help="record the numbers of sentences that are right")
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    if unknown := [t for t in args.tests if t not in TESTS]:
        ap.error("no test " + ", ".join(unknown) + "; the tests are " + ", ".join(TESTS))
    recorded = {}
    if os.path.exists(COUNTS):
        with open(COUNTS, encoding="utf-8") as f:
            recorded = json.load(f)
    counts = recorded.setdefault(str(args.sample), {})
    failed = False
    for name in args.tests or TESTS:
        start = time.time()
        module = importlib.import_module("wordings." + name)
        every = 1 if name == "pairs" else args.sample
        found, errors = collections.Counter(), []
        for kind, text, info in module.test(lambda texts: run(args.checker, texts, jobs=args.jobs), every):
            found[kind] += 1
            if kind not in ("right", "unread"):
                errors.append((kind, text, info))
        numbers = ", ".join(f"{n} {kind}" for kind, n in sorted(found.items(), key=lambda x: x[0] not in ("right", "unread")))
        print(f"{name}: {numbers} ({time.time() - start:.0f} s)")
        for kind, text, info in errors[:SHOWN]:
            print(f"  {kind}: {text}".replace("\n", " "))
            for line in info:
                print("      " + str(line)[:400])
        if len(errors) > SHOWN:
            print(f"  and {len(errors) - SHOWN} more")
        if args.update:
            counts[name] = found["right"]
        elif found["right"] < counts.get(name, 0):
            print(f"  only {found['right']} sentences are right, and {counts[name]} were before (tests/wordings-counts.json)")
            failed = True
        failed |= bool(errors)
    if args.update:
        with open(COUNTS, "w", encoding="utf-8", newline="\n") as f:
            json.dump(recorded, f, indent=2, sort_keys=True)
            f.write("\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
