#!/usr/bin/env python3
"""Work on one row of the ledger of what Mathlib has and the vocabulary does not.

    python scripts/mathlib_item.py next [-n 10] [--shape S] [--curated]
                                              the next open rows, in the order of work
    python scripts/mathlib_item.py card NAME  the row, its neighbour's entries (the examples to
                                              copy) and the recipe of its shape
    python scripts/mathlib_item.py try FIELD 'SENTENCES'
                                              how the field reads the sentences (a lemma around
                                              each, unless they begin with \\begin): the Lean
                                              statement of each claim, or what is not read
    python scripts/mathlib_item.py gate [ARTICLE]
                                              the gate of an item, in one report (below)
    python scripts/mathlib_item.py mark NAME done|stuck|skip [NOTE...]
                                              record the outcome in the ledger
    python scripts/mathlib_item.py covered [--apply] [--min-words N]
                                              open rows whose words all occur in one entry of
                                              docs/glossary.md: read in other words already
                                              (a hint: words in common are not a reading; `--apply --only NAME,NAME` records the
                                              rows you have looked at as `skip`, with the entry)

The gate (every stage reports `ok` or `FAIL`, and a failure shows the first lines of what went
wrong; a stage that fails stops the gate):

  1 build      `lake build leanify glossary` (the vocabulary is Lean code: 20 s to 2 min)
  2 phrases    `lake exe glossary --bundles`: no phrase of two fields has several meanings
  3 models     the glossary and tests/ModelsCheck/Check.lean are regenerated, and Check.lean
               builds: every Lean meaning of the vocabulary is the Mathlib statement (`rfl`)
  4 article    ARTICLE (default: every tests/Gap*/article.tex) is read as its check.txt says
               (`--accept` rewrites check.txt and the pin of Compiled.lean: look at the diff first), and its library builds,
               so the kernel checks the proofs of the claims
  5 readings   every other expected output of `ci.sh checks` is unchanged (rule 12 of AGENTS.md)

`--fast` stops after stage 4 (about a minute); stage 5 takes a few minutes and is the last
thing to run before a commit.
"""
import argparse
import csv
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEDGER = os.path.join(ROOT, "mathlib-gap", "ledger.tsv")
LIBRARY = os.path.join(ROOT, "Leanify", "Library")
LEAN = "lake"

RECIPES = {
    "class-prop": """\
A class that is a property of a type (`[TopologicalSpace X] [SequentialSpace X]`): an adjective.
  1. Leanify/Library/<Field>.lean, `classes`: add at the end (next free number N)
       { name := w!"sequential", lean := w!"SequentialSpace", needs := [13], prop := true },  -- N
     `needs` are the classes it asks for (the numbers of `classes`; `classes_missing` of the row
     names the ones to add first). Copy the neighbour's row.
  2. same file, `kindMods`: kindAdj phrase!"sequential" N "(Mathlib `SequentialSpace`)"
     (a phrase with `$T_3$` is written as PItem list: see `T3` there).
  3. <Field>Model.lean: `import` the module of the row (column `module`) if not imported yet.
  4. test: "Let $X$ be a sequential topological space. Then $X$ is sequential." (try, then gate)""",
    "class-data": """\
A class that is structure on a type (`[Monoid G] [MulAction G X]`): a noun (a `kind`).
  1. `classes`: { name := w!"semiring", lean := w!"Semiring", gives := [3, 6, 7, 23],
                  carried := [.add, .mul] },  -- N
     `gives` are the classes it extends (so the claims may use their operations), `carried`
     the operations the type carries. Data that is not a plain class on one type (two types,
     an action) takes `args := [.par 1, .par 2]` like `domain` and `product`.
  2. `kinds`: kind phrase!"semiring" phrase!"semirings" [N] "(Mathlib `Semiring`)"
  3. the import in <Field>Model.lean; test: "Let $R$ be a semiring. Then $R$ has a zero." """,
    "pred": """\
A predicate with the type or an element as argument (`IsPathConnected s`, `IsGδ s`).
  1. `table` of the field (constants): a row with the TeX name and the Lean name,
       (SP ⟶ .prop, w!"\\\\operatorname{PathConnected}", w!"IsPathConnected", [cls 13]),  -- N
     SP: a set of the type, P: an element, PQ: a map from P to Q, `cls c` the classes asked for.
  2. the English word for it: `preS` (an adjective of a set: preS phrase!"path-connected"
     (k1 N) "..."), `elemAdj` (of an element), `mapAdj`/`mapNoun` (of a map: `kk1 N`).
  3. if Mathlib's signature does not fit the table (an implicit class, two classes the table cannot
     name), add an `abbrev` in <Field>Model.lean: `abbrev IsSelfAdjointOf [Mul R] [Star R] (a : R)
     : Prop := IsSelfAdjoint a`, and use it as the Lean name (`Leanify.Types.IsSelfAdjointOf`).
  4. test: "Let $X$ be a topological space and $A\\\\subseteq X$ path-connected. Then ..." """,
    "func": """\
A function: a name in a formula and an English `notion` ("the connected component of $x$").
  1. `table` row as for a predicate, with the function type: (P ⟶ SP, w!"\\\\operatorname{cc}",
     w!"connectedComponent", [cls 13]),  -- N
  2. `notions`: { name := phrase!"connected component of $v$", ty := P ⟶ SP, value := .constAt N [P],
                  doc := "(Mathlib `connectedComponent`)" }
  3. on the reals (a function of the analysis fields): a `symbols` entry of the field's vocab,
     `{ sym := w!"artanh", ty := .real ⟶ .real, const := some i, doms := [some openBall], ... }`
     (`doms`: where it is defined), copy Hyperbolic.lean.
  4. a Mathlib name that is overloaded (`gcd`, `lcm`): a wrapper in <Field>Model.lean (`gcdOf`).
  5. test: a claim that Mathlib proves with a lemma of the same name; the proof is that lemma.""",
    "method": """\
A method of a structure (`Finset.card`, `Polynomial.degree`): same as `func`, but its argument is
an object that a noun gives. Copy the entry of the neighbour, in `methods` of the vocab.""",
}


def read_ledger():
    with open(LEDGER, encoding="utf-8", newline="") as f:
        rd = csv.reader(f, delimiter="\t", quoting=csv.QUOTE_NONE)
        header = next(rd)
        rows = [dict(zip(header, r + [""] * (len(header) - len(r)))) for r in rd]
    return header, rows


def write_ledger(header, rows):
    with open(LEDGER, "w", encoding="utf-8", newline="") as f:
        for r in [header] + [[row[c] for c in header] for row in rows]:
            f.write("\t".join(r) + "\n")


def run(cmd, **kw):
    return subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kw)


def cmd_next(a):
    _, rows = read_ledger()
    n = 0
    for r in rows:
        if r["status"] != "open" or r["classes_missing"]:
            continue
        if a.shape and r["shape"] != a.shape:
            continue
        if a.curated and not r["curated"]:
            continue
        print(f'{r["rank"]:>5} {r["shape"]:<10} {r["name"]:<40} {r["phrase"][:40]:<40} {r["uses"]:>5} {r["curated"]}')
        n += 1
        if n >= a.n:
            break


def example_entries(neighbour):
    """The lines of the library that mention the neighbour's Lean name: the entries to copy."""
    if not neighbour:
        return []
    short = neighbour.split(".")[-1]
    pat = re.compile(r'(?<![\w.])' + re.escape(short) + r'(?![\w])')
    out = []
    for dirpath, _, files in os.walk(LIBRARY):
        for fn in sorted(files):
            if not fn.endswith(".lean") or fn.endswith("Model.lean"):
                continue
            path = os.path.join(dirpath, fn)
            for i, line in enumerate(open(path, encoding="utf-8"), 1):
                if pat.search(line) and ("w!\"" in line or "lean :=" in line):
                    out.append(f"{os.path.relpath(path, ROOT)}:{i}: {line.strip()[:200]}")
    return out[:6]


def cmd_card(a):
    _, rows = read_ledger()
    hit = [r for r in rows if r["name"] == a.name or r["name"].split(".")[-1] == a.name]
    if not hit:
        sys.exit(f"{a.name}: not in the ledger (covered already, blocked, or not an object)")
    for r in hit:
        print("== " + r["name"] + f'  [{r["status"]}, {r["shape"]}, rank {r["rank"]}]')
        for c in ("phrase", "curated", "uses", "classes", "classes_missing", "neighbour", "field", "module", "note"):
            if r.get(c):
                print(f"{c:>16}: {r[c]}")
        print(f'{"sig":>16}: {r["sig"]}')
        print(f'{"doc":>16}: {r["doc"]}')
        ex = example_entries(r["neighbour"])
        if ex:
            print("-- entries of the neighbour (the examples to copy):")
            for e in ex:
                print("   " + e)
        print("-- recipe:")
        print(RECIPES.get(r["shape"], "(no recipe for this shape)"))


PREAMBLE = r"""\documentclass{article}
\usepackage{amsmath,amssymb,amsthm}
\usepackage[vocab=%s]{leanify}
\newtheorem{lemma}{Lemma}
\begin{document}
%s
\end{document}
"""


def cmd_try(a):
    body = a.text if "\\begin{" in a.text else "\\begin{lemma}\n%s\n\\end{lemma}" % a.text
    d = tempfile.mkdtemp(prefix="try", dir=os.path.join(ROOT, ".mathlib-gap")) if os.path.isdir(
        os.path.join(ROOT, ".mathlib-gap")) else tempfile.mkdtemp(prefix="try")
    path = os.path.join(d, "article.tex")
    with open(path, "w", encoding="utf-8") as f:
        f.write(PREAMBLE % (a.field, body))
    r = run([os.path.join(ROOT, ".lake/build/bin/leanify"), "check", path, "--vocab", a.field, "--claims", "--defined"])
    print(r.stdout.replace(path, "article.tex"), end="")
    return r.returncode


def stage(name, cmd, show=25):
    r = run(cmd)
    if r.returncode == 0:
        print(f"ok    {name}")
        return True, r.stdout
    print(f"FAIL  {name}")
    lines = r.stdout.splitlines()
    err = [l for l in lines if "error" in l.lower() or "DIFF" in l or l.startswith(("<", ">"))] or lines
    print("\n".join("      " + l[:230] for l in err[:show]))
    return False, r.stdout


def cmd_gate(a):
    ok, _ = stage("1 build     (lake build leanify glossary)", [LEAN, "build", "leanify", "glossary"])
    if not ok:
        return 1
    ok, _ = stage("2 phrases   (glossary --bundles)", [LEAN, "exe", "glossary", "--bundles"])
    if not ok:
        return 1
    for out, flag in (("docs/glossary.md", None), ("tests/ModelsCheck/Check.lean", "--models")):
        r = run([LEAN, "exe", "glossary"] + ([flag] if flag else []))
        if r.returncode != 0:
            print("FAIL  3 models    (glossary)")
            print(r.stdout[:2000])
            return 1
        with open(os.path.join(ROOT, out), "w", encoding="utf-8") as f:
            f.write(r.stdout)
    ok, _ = stage("3 models    (the glossary and ModelsCheck are rewritten; ModelsCheck builds)", [LEAN, "build", "ModelsCheck"])
    if not ok:
        return 1
    articles = [a.article] if a.article else sorted(
        os.path.join("tests", d, "article.tex") for d in os.listdir(os.path.join(ROOT, "tests")) if d.startswith("Gap"))
    for art in articles:
        d = os.path.dirname(art)
        args = open(os.path.join(ROOT, d, "check.args"), encoding="utf-8").read().split()
        r = run([".lake/build/bin/leanify", "check", art] + args)
        exp = os.path.join(ROOT, d, "check.txt")
        old = open(exp, encoding="utf-8").read() if os.path.exists(exp) else ""
        if r.stdout != old:
            if a.accept:
                with open(exp, "w", encoding="utf-8") as f:
                    f.write(r.stdout)
                print(f"ok    4 article    {art}: check.txt rewritten (git diff shows what changed)")
            else:
                print(f"FAIL  4 article    {art} is not read as {d}/check.txt says (--accept to rewrite it); now:")
                print("\n".join("      " + l[:230] for l in r.stdout.splitlines()[-12:]))
                return 1
        if a.accept:
            r = run([".lake/build/bin/leanify", "prepare", art, "--lean", os.path.join(d, "Compiled.lean")])
            print(f"ok    4 article    {art}: pin updated" if r.returncode == 0 else "FAIL  prepare\n" + r.stdout[:600])
        lib = os.path.basename(d)
        ok, out = stage(f"4 article    {lib}: certificate builds", [LEAN, "build", lib])
        if not ok:
            return 1
        m = re.findall(r"(\d+) claims: .*", out)
        for l in out.splitlines():
            if "claims:" in l and "justified" in l:
                print("      " + l.split("info: ")[-1][:200])
    if a.fast:
        print("(--fast: stage 5, the other readings, not run)")
        return 0
    ok, out = stage("5 readings   (ci.sh checks)", ["bash", "scripts/ci.sh", "checks"], show=30)
    if ok:
        for l in out.splitlines():
            if "readings unchanged" in l:
                print("      " + l)
    return 0 if ok else 1


def words_of(name):
    """The English words of a Lean name: `Nat.fermatNumber` -> fermat number."""
    last = name.split(".")[-1].replace("'", "").replace("_", " ")
    ws = re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+", last)
    ws = [w.lower() for w in ws]
    stop = {"is", "has", "of", "nat", "int", "real", "the", "a", "on", "at", "with", "to"}
    return [w for w in ws if w not in stop]


def stem(w):
    return w[:-1] if len(w) > 3 and w.endswith("s") else w


def glossary_entries():
    """(field, phrase words) of every row of the tables of docs/glossary.md."""
    out, field = [], ""
    for line in open(os.path.join(ROOT, "docs", "glossary.md"), encoding="utf-8"):
        m = re.match(r"## `(\w+)`", line)
        if m:
            field = m.group(1)
        elif line.startswith("| ") and not line.startswith(("| ---", "| Noun", "| Adjective", "| Notion", "| Method")):
            first = line.split("|")[1].strip()
            ws = re.findall(r"[a-zA-Zäöüß]+", first.lower())
            if ws:
                out.append((field, first, {stem(w) for w in ws}))
    return out


def cmd_covered(a):
    header, rows = read_ledger()
    entries = glossary_entries()
    only = set(a.only.split(",")) if a.only else set()
    n = 0
    for r in rows:
        if r["status"] != "open":
            continue
        ws = {stem(w) for w in words_of(r["name"])}
        if len(ws) < a.min_words:
            continue
        hit = next(((f, p) for f, p, es in entries if ws <= es and len(es) <= len(ws) + a.slack), None)
        if not hit:
            continue
        n += 1
        print(f'{r["rank"]:>5} {r["name"]:<38} -> {hit[0]}: {hit[1][:60]}')
        if a.apply and r["name"] in only:
            r["status"] = "skip"
            r["note"] = f"read in other words: field {hit[0]}, `{hit[1][:60]}`"
    if a.apply:
        write_ledger(header, rows)
    print(f"{n} rows listed" + (f", {sum(1 for r in rows if r['name'] in only and r['status'] == 'skip')} recorded as skip" if a.apply else ""))


def cmd_mark(a):
    header, rows = read_ledger()
    hit = [r for r in rows if r["name"] == a.name]
    if not hit:
        sys.exit(f"{a.name}: not in the ledger")
    for r in hit:
        r["status"] = a.status
        r["note"] = " ".join(a.note).replace("\t", " ")
    write_ledger(header, rows)
    print(f"{a.name}: {a.status}")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    n = s.add_parser("next")
    n.add_argument("-n", type=int, default=10)
    n.add_argument("--shape")
    n.add_argument("--curated", action="store_true", help="only rows of Mathlib's curated lists")
    n.set_defaults(f=cmd_next)
    c = s.add_parser("card")
    c.add_argument("name")
    c.set_defaults(f=cmd_card)
    t = s.add_parser("try")
    t.add_argument("field")
    t.add_argument("text")
    t.set_defaults(f=cmd_try)
    g = s.add_parser("gate")
    g.add_argument("article", nargs="?")
    g.add_argument("--fast", action="store_true")
    g.add_argument("--accept", action="store_true")
    g.set_defaults(f=cmd_gate)
    cv = s.add_parser("covered")
    cv.add_argument("--apply", action="store_true", help="record as skip the rows named by --only")
    cv.add_argument("--only", help="NAME,NAME: the rows (read the list first: words in common are not a reading)")
    cv.add_argument("--min-words", type=int, default=1)
    cv.add_argument("--slack", type=int, default=1, help="words of the entry beyond the row's own")
    cv.set_defaults(f=cmd_covered)
    m = s.add_parser("mark")
    m.add_argument("name")
    m.add_argument("status", choices=["open", "done", "stuck", "skip"])
    m.add_argument("note", nargs="*")
    m.set_defaults(f=cmd_mark)
    a = p.parse_args()
    sys.exit(a.f(a) or 0)


if __name__ == "__main__":
    main()
