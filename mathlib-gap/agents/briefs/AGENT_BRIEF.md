# Brief: drafting vocabulary batches for leanify (do NOT edit the repo)

Repo: /home/claude/leanify (LaTeX -> Lean). Goal: rows of `mathlib-gap/ledger.tsv` with status `stuck`
(Mathlib declarations the vocabulary of field `types` cannot say yet) get a vocabulary entry + a test sentence + a proof,
or a justified `skip`. Columns (tab separated): 1 rank, 2 status, 3 shape, 4 name, 5 note, 8 uses, 14 sig, 15 doc, 16 module.
List your group with e.g.
  awk -F'\t' '$2=="stuck" && $5 ~ /categories/ {print $8"\t"$4"\t"substr($14,1,200)}' mathlib-gap/ledger.tsv | sort -nr

## Hard rules
- You must NOT modify anything under /home/claude/leanify (no edits, no git, no `lake build`, do not run gen scripts:
  `Batch.write` edits the repo). The machine has 2 cores / 7 GB; one build at a time.
- Work only in your own directory /tmp/agent-<letter>/.
- To typecheck Lean wrappers, write /tmp/agent-<letter>/Scratch.lean starting with
  `import Leanify.Library.TypesModel` plus the Mathlib imports you need, `namespace Leanify.Types`, your wrappers, `end Leanify.Types`, and run
  cd /home/claude/leanify && export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH && timeout 900 flock /tmp/leanify-build.lock lake env lean /tmp/agent-<letter>/Scratch.lean
  (the flock serialises with other builds; it may wait a long time while a gate runs - that is expected, just wait).
  Also put a proof of each test claim's Lean content in Scratch.lean when it is more than `rfl`/`assumption`.
- To test whether a SENTENCE FORM with EXISTING vocabulary is read (binders, kinds), you may run
  python3 scripts/mathlib_item.py try types '\begin{lemma}...\end{lemma}'   (read-only; new phrases of yours are of course unknown).

## What to study first (read, do not change)
- /tmp/probe/lib.py (class Batch: const/mod/notion/claim, lists classes/kinds/kmods/nouns/mods/notions/wr/imps/done), and the
  generators /tmp/probe/gen15.py ... gen20.py: these are the pattern your deliverable must follow exactly.
- Leanify/Library/Types.lean: helpers near the top (P, Q, SP, SQ, PQ, GR, POL, cls, clsOver, clsR, k1/k2 for constants at one
  type [P], kk1/kk2 for constants at two types [P, Q], lamT, close, kind, kindOf, kindOver, kindAdj, kindNum, subsetNoun ...),
  and the open segment `namespace SegA` at the end. Search it for neighbours of your rows (same Mathlib namespace) and copy their style.
- Leanify/Library/TypesModel.lean: existing wrappers (finsetOf, finsetsOf, setsOf, permOf, SmallCategory, ...Of abbreviations).
- tests/Gap*/article.tex: sentence forms that are read (binders such as `Let $C$ be a category`, `Let $X$ be a measurable space`,
  `Let $\mathcal{A}$ be a set of subsets of $X$`, `Let $(A_i)_{i\in I}$ be a family of subsets of $X$`, `Let $R$ be a relation from $X$ to $Y$`).
- mathlib-gap/backlog.md (end) and docs/writing.md for what was added recently and what is known not to work.

## Conventions and pitfalls
- Wrapper style: `abbrev fooOf {α : Type} [Cls α] (args) : T := Mathlib.thing ...`, types in `Type` (universe 0), instance
  binders in the same order as the `needs` list of the constant. Natural-number arguments are reals: `(n : ℝ)` used as `⌊n⌋₊` (ints `⌊n⌋`).
  Finsets are finite `Set`s through `finsetOf`. An argument that is a proof is replaced by `if h : hyp then ... else Classical.arbitrary _`.
  Predicates that are structures/data become `Nonempty (...)`.
- A constant whose type mentions only P but whose `needs` mention Q is fine (Q is found from the classes), see `orbitOf`.
- A mod/notion using a constant at two types must use kk1/kk2 or `.constAt (C0 + c) [P, Q]`.
- Phrases: must not begin with grammar words (greatest, least, number of, largest, set of, collection of, maximal, bounded, closed);
  a participle followed by `with $v$` is misread (use along/to/under/by); `or` inside adjectives is misread; a phrase must not begin
  with another phrase of the same kind unless that one is prenominal; hyphenated coinages work (`block-partitioning`);
  words like element/irreducible/convex/family/polynomial inside phrases can be taken by other readings; lower-case only.
- A `Let $y$ be the <notion>` of polynomial type is not read; state a property instead.
- Not readable at present (do not build on them): sets of maps as subjects, a family of maps indexed by its own domain,
  three-type entries without class needs, families of types that are truly dependent.
- Test claims may be thin (`If P, then P.`, `Then $y=y$.`) but prefer a true Mathlib lemma where cheap.
- Skip (with a one-line reason) rows that are auxiliary terms of a definition, proof-carrying data without a prose name,
  universe/implementation devices, or duplicates of something already said.

## Deliverables in /tmp/agent-<letter>/
1. gen.py - a generator in the style of gen19.py/gen20.py (NOT run), ending with `b.write('<tag>')`, with `b.imps` and every
   Mathlib name registered through `const(..., mathlib=...)` or `b.done.append`.
2. Scratch.lean - all wrappers (and nontrivial proofs) that typechecked, with the exact command output saved to scratch.log.
3. REPORT.md - table: ledger name | phrase | test sentence | status (drafted / skip + reason / needs core capability + which).
   Be explicit about anything you could not verify. Aim for as many rows of your group as are honestly sayable; quality over count.
Your final message: a short summary (counts drafted / skip / blocked, and the main risks).

## Addendum (round 2) - learned from round 1
- Your rows are in a TSV file named in your prompt (same columns as the ledger); they include rows that the previous round
  left as blocked, so first check mathlib-gap/backlog.md (end) for what is known to need a core capability, and do not redo it.
- `scripts/mathlib_item.py try` writes into the repo and is refused for you. To test a sentence with the EXISTING vocabulary, write
  a small article in your own directory (copy the preamble of tests/GapMapSets/article.tex) and run
  cd /home/claude/leanify && .lake/build/bin/leanify check /tmp/agent-<letter>/t.tex --vocab types
- Mathlib modules that have an .olean but no .olean.private cannot be imported by a plain `lake env lean` file; round 1 compiled
  them privately (see /tmp/agent-a/buildpriv.sh, /tmp/agent-b/tools/build_missing.sh). `lake build` in the main session builds
  them by itself, so using such modules is fine.
- New since round 1: measures are objects (`Let $\mu$ be a measure on $X$.`, see tests/GapMeasures2); relations of three types via
  `kindRel ... true` (tests/GapFiniteAlg3); constants table of SegA is `table1 ++ table2` (lib.py appends correctly).
- More phrase pitfalls: no `non-` prefix (write another word); a notion must not contain `from $v$ to $v$` (read as a morphism
  signature; use `of $v$ into $v$`); only use an EXISTING phrase in a test claim after grepping it in Types.lean; in proofs about
  wrappers with `open Classical`, `exact lemma _ _` fails on decidability instances: use `apply`, or unfold and `positivity`.
- REPORT.md may not be writable for you; then put the full table in your final message. Status cell must start with exactly one of
  `drafted`, `skip: <reason>`, `blocked: <capability>`.
