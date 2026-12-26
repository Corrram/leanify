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
    python scripts/mathlib_item.py article new NAME --region SegX --title T --desc D [--template GapRelations]
                                              a new test article tests/NAME (its files, an empty
                                              article and proofs, its library in the region of
                                              lakefile.toml: `SegX` or `Numbers`)
    python scripts/mathlib_item.py article add NAME LABEL 'SENTENCES' 'TACTICS'
                                              a lemma at the end of tests/NAME/article.tex and its
                                              proof `proofK` (K: the number of the lemma, from 0)
    python scripts/mathlib_item.py article refresh NAME
                                              the pin and check.txt of tests/NAME written again, and
                                              what is not read; lemmas without a proof
    python scripts/mathlib_item.py covered [--apply] [--min-words N]
                                              open rows whose words all occur in one entry of
                                              docs/glossary.md: read in other words already
                                              (a hint: words in common are not a reading; `--apply --only NAME,NAME` records the
                                              rows you have looked at as `skip`, with the entry)

The gate (every stage reports `ok` or `FAIL`, and a failure shows the first lines of what went
wrong; a stage that fails stops the gate):

  1 build      `lake build leanify glossary` (the vocabulary is Lean code: 20 s to 2 min)
  2 phrases    `lake exe glossary --bundles`: no phrase of two fields has several meanings;
               `--names`: the printed name of a constant shows all of its arguments, and no
               other notion has it
  3 models     the glossary and tests/ModelsCheck/Check.lean are regenerated, and Check.lean
               builds: every Lean meaning of the vocabulary is the Mathlib statement (`rfl`)
  4 article    ARTICLE (default: every tests/Gap*/article.tex) is read as its check.txt says
               (`--accept` rewrites check.txt and the pin of Compiled.lean: look at the diff first), and its library builds,
               so the kernel checks the proofs of the claims
  5 readings   every other expected output of `ci.sh checks` is unchanged (rule 12 of AGENTS.md)

`--fast` stops after stage 4 (about a minute); stage 5 takes a few minutes and is the last
thing to run before a commit. `--quick` is `--fast` with the incremental sample of stage 4 even
when a full gate is due (a core change): the full gate is deferred, and the next full gate (no
flag) catches up, since the stamp records only full gates.
"""
import argparse
import csv
import os
import re
import collections
import time
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEDGER = os.path.join(ROOT, "mathlib-gap", "ledger.tsv")
LIBRARY = os.path.join(ROOT, "Leanify", "Library")
LEAN = "lake"
# (the checker; an absolute path with its extension, which Windows needs to start it)
LEANIFY = os.path.join(ROOT, ".lake", "build", "bin", "leanify" + (".exe" if os.name == "nt" else ""))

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
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(PREAMBLE % (a.field, body))
    r = run([LEANIFY, "check", path, "--vocab", a.field, "--claims", "--defined"])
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


STAMP = os.path.join(ROOT, ".lake", "gate-full.stamp")
SAMPLE = 12


def git(*args):
    r = subprocess.run(["git"] + list(args), cwd=ROOT, capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def norm_lines(text):
    """The lines of a vocabulary file as a multiset that ignores layout: a table split into
    chunks (`def table3 … := [`, `]`, a trailing comma) is the same table."""
    c = collections.Counter()
    for l in text.splitlines():
        l = l.strip().rstrip(",")
        if not l or l in ("]", "[") or re.match(r"def table\d* ", l) or l.startswith("def table :"):
            continue
        c[l] += 1
    return c


def full_gate_reason(a):
    """Why the certificates of all articles must be built (None: the new and changed ones and a
    sample suffice). The full build is needed when the core changed, or when a vocabulary file
    lost or changed a line (a meaning an old certificate may use); entries only added are
    seen by stage 5, which compares every reading."""
    if a.full:
        return "asked with --full"
    if not os.path.exists(STAMP):
        return "no full gate recorded yet"
    stamp = open(STAMP, encoding="utf-8").read().strip()
    if git("cat-file", "-e", stamp + "^{commit}") is None:
        return "the commit of the last full gate is unknown"
    files = (git("diff", "--name-only", stamp, "--", "Leanify") or "").split()
    files += [f for f in (git("ls-files", "--others", "--exclude-standard", "Leanify") or "").split()]
    for f in sorted(set(files)):
        if not f.startswith("Leanify/Library/"):
            return f"the core changed ({f})"
        old = git("show", f"{stamp}:{f}")
        if old is None:
            continue   # a new file of the vocabulary
        new = open(os.path.join(ROOT, f), encoding="utf-8").read()
        if norm_lines(old) - norm_lines(new):
            return f"{f} lost or changed a line"
    return None


def changed_articles(since=None):
    """The test articles changed since the last full gate (or since `since`, a commit: `--quick`
    takes HEAD, so that only the articles of the work in progress are built)."""
    stamp = since or open(STAMP, encoding="utf-8").read().strip()
    names = (git("diff", "--name-only", stamp, "--", "tests") or "").split()
    names += (git("ls-files", "--others", "--exclude-standard", "tests") or "").split()
    return {n.split("/")[1] for n in names if n.count("/") >= 2}


def cmd_gate(a):
    ok, _ = stage("1 build     (lake build leanify glossary)", [LEAN, "build", "leanify", "glossary"])
    if not ok:
        return 1
    ok, _ = stage("2 phrases   (glossary --bundles)", [LEAN, "exe", "glossary", "--bundles"])
    if not ok:
        return 1
    ok, _ = stage("2 names     (glossary --names)", [LEAN, "exe", "glossary", "--names"])
    if not ok:
        return 1
    for out, flag in (("docs/glossary.md", None), ("tests/ModelsCheck/Check.lean", "--models")):
        r = run([LEAN, "exe", "glossary"] + ([flag] if flag else []))
        if r.returncode != 0:
            print("FAIL  3 models    (glossary)")
            print(r.stdout[:2000])
            return 1
        with open(os.path.join(ROOT, out), "w", encoding="utf-8", newline="\n") as f:
            f.write(r.stdout)
    ok, _ = stage("3 models    (the glossary and ModelsCheck are rewritten; ModelsCheck builds)", [LEAN, "build", "ModelsCheck"])
    if not ok:
        return 1
    articles = [a.article] if a.article else sorted(
        f"tests/{d}/article.tex" for d in os.listdir(os.path.join(ROOT, "tests")) if d.startswith("Gap"))
    # (the whole gate without --accept leaves the readings to stage 5, which compares every
    # check.txt, and does not read each article twice)
    for art in (articles if (a.article or a.accept) else []):
        d = os.path.dirname(art)
        args = open(os.path.join(ROOT, d, "check.args"), encoding="utf-8").read().split()
        r = run([LEANIFY, "check", art] + args)
        exp = os.path.join(ROOT, d, "check.txt")
        old = open(exp, encoding="utf-8").read() if os.path.exists(exp) else ""
        if r.stdout != old:
            if a.accept:
                with open(exp, "w", encoding="utf-8", newline="\n") as f:
                    f.write(r.stdout)
                print(f"ok    4 article    {art}: check.txt rewritten (git diff shows what changed)")
            else:
                print(f"FAIL  4 article    {art} is not read as {d}/check.txt says (--accept to rewrite it); now:")
                print("\n".join("      " + l[:230] for l in r.stdout.splitlines()[-12:]))
                return 1
        if a.accept:
            r = run([LEANIFY, "prepare", art, "--lean", d + "/Compiled.lean"])
            print(f"ok    4 article    {art}: pin updated" if r.returncode == 0 else "FAIL  prepare\n" + r.stdout[:600])
    # (one `lake build` of all the certificates: lake starts once and uses every core; the
    # loop below then finds each article built and only reports it)
    full = True
    if not a.article:
        libs = [os.path.basename(os.path.dirname(art)) for art in articles]
        why = full_gate_reason(a)
        full = why is not None and not a.quick
        if why is not None and a.quick:
            print(f"      --quick: a full gate is due ({why}); it is deferred, the sample below is not one")
        if full:
            print(f"      all {len(libs)} certificates: {why}")
        else:
            changed = changed_articles("HEAD" if a.quick else None) & set(libs)
            rest = sorted(set(libs) - changed)
            rnd = random.Random(time.strftime("%Y%m%d%H"))
            sample = rnd.sample(rest, min(SAMPLE, len(rest)))
            print(f"      incremental: the {len(changed)} new or changed articles and {len(sample)} of the other "
                  f"{len(rest)} at random (the vocabulary only grew; stage 5 compares every reading; --full builds all)")
            libs = sorted(changed) + sample
        ok, _ = stage(f"4 articles   ({len(libs)} certificates in one lake build)", [LEAN, "build"] + libs, show=40)
        if not ok:
            return 1
    # (after the one build every certificate is built: a second `lake build` per article would
    # only start lake again, six seconds each)
    for art in (articles if a.article else []):
        d = os.path.dirname(art)
        lib = os.path.basename(d)
        ok, out = stage(f"4 article    {lib}: certificate builds", [LEAN, "build", lib])
        if not ok:
            return 1
        m = re.findall(r"(\d+) claims: .*", out)
        for l in out.splitlines():
            if "claims:" in l and "justified" in l:
                print("      " + l.split("info: ")[-1][:200])
    if a.fast or a.quick:
        print("(--fast/--quick: stage 5, the other readings, not run)")
        return 0
    ok, out = stage("5 readings   (ci.sh checks)", [shutil.which("bash") or "bash", "scripts/ci.sh", "checks"], show=30)
    if ok:
        for l in out.splitlines():
            if "readings unchanged" in l:
                print("      " + l)
        # (a passed full gate of a committed state is the base of the next incremental ones)
        if full and not a.article and not (git("status", "--porcelain", "--", "Leanify") or "").strip():
            with open(STAMP, "w", encoding="utf-8", newline="\n") as f:
                f.write((git("rev-parse", "HEAD") or "").strip() + "\n")
            print("      recorded as the last full gate (.lake/gate-full.stamp)")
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


def article_dir(name):
    return os.path.join(ROOT, "tests", name)


def cmd_article(a):
    d = article_dir(a.name)
    if a.action == "new":
        if os.path.exists(d):
            sys.exit(f"tests/{a.name} exists already")
        t = article_dir(a.template)
        os.makedirs(d)
        for f in ("Compiled.lean", "Article.lean", "Certified.lean", "check.args"):
            txt = open(os.path.join(t, f), encoding="utf-8").read().replace(a.template, a.name)
            if f == "Compiled.lean":
                i = txt.find("(`mathlib-gap/ledger.tsv`)")
                j = txt.find("Regenerate the pin with")
                if i >= 0 and j > i:
                    txt = txt[:i] + "(`mathlib-gap/ledger.tsv`): " + a.desc.strip() + "\n" + txt[j:]
                txt = re.sub(r'"fnv1a64:[0-9a-f]+"', '"fnv1a64:0000000000000000"', txt)
            with open(os.path.join(d, f), "w", encoding="utf-8", newline="\n") as g:
                g.write(txt)
        src = open(os.path.join(t, "article.tex"), encoding="utf-8").read()
        pre = src[:src.index("\\begin{document}") + len("\\begin{document}")]
        desc = "\n% ".join(a.desc.strip().splitlines())
        art = (pre + "\n\n% Entries added from the ledger of what Mathlib has (mathlib-gap/ledger.tsv): " + desc +
               "\n% Every statement is Mathlib's, and its proof is an instance or a lemma of Mathlib.\n"
               "% (A test article of the field `types` stays small: the kernel's audit of such an article\n"
               "% grows faster than the article.)\n\n\\section{" + a.title + "}\n\n\\end{document}\n")
        with open(os.path.join(d, "article.tex"), "w", encoding="utf-8", newline="\n") as g:
            g.write(art)
        proofs = (f"import {a.name}.Article\n\n/-! # Proofs of the claims of `article.tex`\n\n"
                  "Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is\n"
                  "Mathlib's and its proof is an instance or a lemma of Mathlib.\n\n"
                  "* `proofK : obligationK`: claim `K` is meaningful and holds. -/\n\n"
                  f"namespace {a.name}.Proofs\nopen {a.name} Leanify.Types\n\nend {a.name}.Proofs\n")
        with open(os.path.join(d, "Proofs.lean"), "w", encoding="utf-8", newline="\n") as g:
            g.write(proofs)
        lf = os.path.join(ROOT, "lakefile.toml")
        txt = open(lf, encoding="utf-8").read()
        start = f"# «{a.region}: test articles»"
        i = txt.find(start)
        if i < 0:
            sys.exit(f"lakefile.toml has no region {start}")
        j = txt.find("\n# (end of", i)
        block = (f"[[lean_lib]]\n# Entries added from the ledger of what Mathlib has (mathlib-gap/): {a.title}.\n"
                 f'name = "{a.name}"\nsrcDir = "tests"\nglobs = ["{a.name}.+"]\n\n')
        txt = txt[:j + 1] + block + txt[j + 1:]
        with open(lf, "w", encoding="utf-8", newline="\n") as g:
            g.write(txt)
        print(f"tests/{a.name}: created from tests/{a.template}; its library is in the region {a.region} of lakefile.toml")
        return 0
    if a.action == "add":
        art = os.path.join(d, "article.tex")
        txt = open(art, encoding="utf-8").read()
        k = txt.count("\\begin{lemma}")
        i = txt.rindex("\\end{document}")
        txt = txt[:i] + "\\begin{lemma}\\label{%s}\n%s\n\\end{lemma}\n\n" % (a.label, a.sentence.strip()) + txt[i:]
        with open(art, "w", encoding="utf-8", newline="\n") as g:
            g.write(txt)
        pf = os.path.join(d, "Proofs.lean")
        p = open(pf, encoding="utf-8").read()
        i = p.rindex(f"end {a.name}.Proofs")
        tac = "\n  ".join(a.tactics.strip().splitlines())
        p = p[:i] + f"theorem proof{k} : obligation{k} := ⟨True.intro, by\n  unfold claim{k}; {tac}⟩\n" + ("\n" if p[i-2:i] != "\n\n" else "") + p[i:]
        p = p.replace(f"⟩\n\nend {a.name}.Proofs", f"⟩\n\nend {a.name}.Proofs")
        with open(pf, "w", encoding="utf-8", newline="\n") as g:
            g.write(p)
        print(f"tests/{a.name}: lemma {k} ({a.label}) and proof{k} added")
        return 0
    if a.action == "refresh":
        art = f"tests/{a.name}/article.tex"
        r = run([LEANIFY, "prepare", art, "--lean", f"tests/{a.name}/Compiled.lean"])
        if r.returncode != 0:
            print(r.stdout[:2000])
            return 1
        args = open(os.path.join(d, "check.args"), encoding="utf-8").read().split()
        r = run([LEANIFY, "check", art] + args)
        with open(os.path.join(d, "check.txt"), "w", encoding="utf-8", newline="\n") as g:
            g.write(r.stdout)
        lines = r.stdout.splitlines()
        for l in lines:
            if "warning" in l or "error" in l:
                print(l[:300])
        for l in lines[-3:]:
            print(l)
        claims = len([l for l in lines if re.search(r"info: claim \d+:", l)])
        proofs = len(re.findall(r"^theorem proof\d+", open(os.path.join(d, "Proofs.lean"), encoding="utf-8").read(), re.M))
        lemmas = open(os.path.join(d, "article.tex"), encoding="utf-8").read().count("\\begin{lemma}")
        print(f"lemmas {lemmas}, claims {claims}, proofs {proofs}" +
              ("" if claims == proofs == lemmas else "  <- every lemma needs one claim and one proof"))
        return 0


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
    g.add_argument("--full", action="store_true")
    g.add_argument("--quick", action="store_true",
                   help="stages 1-4 with the incremental sample even when a full gate is due; no stage 5")
    g.add_argument("--accept", action="store_true")
    g.set_defaults(f=cmd_gate)
    cv = s.add_parser("covered")
    cv.add_argument("--apply", action="store_true", help="record as skip the rows named by --only")
    cv.add_argument("--only", help="NAME,NAME: the rows (read the list first: words in common are not a reading)")
    cv.add_argument("--min-words", type=int, default=1)
    cv.add_argument("--slack", type=int, default=1, help="words of the entry beyond the row's own")
    cv.set_defaults(f=cmd_covered)
    ar = s.add_parser("article")
    ar.add_argument("action", choices=["new", "add", "refresh"])
    ar.add_argument("name")
    ar.add_argument("label", nargs="?")
    ar.add_argument("sentence", nargs="?")
    ar.add_argument("tactics", nargs="?")
    ar.add_argument("--region", default="SegA")
    ar.add_argument("--template", default="GapRelations")
    ar.add_argument("--title", default="Entries from the ledger")
    ar.add_argument("--desc", default="")
    ar.set_defaults(f=cmd_article)
    m = s.add_parser("mark")
    m.add_argument("name")
    m.add_argument("status", choices=["open", "done", "stuck", "skip"])
    m.add_argument("note", nargs="*")
    m.set_defaults(f=cmd_mark)
    a = p.parse_args()
    sys.exit(a.f(a) or 0)


if __name__ == "__main__":
    main()
