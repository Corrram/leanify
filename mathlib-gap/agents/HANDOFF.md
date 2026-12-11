# Full Mathlib support: how the agent work runs, and how to continue it on blackie

Written 2026-12-09 by the cloud session that ran the work so far (main at `7d237c1`). A local Claude Code session
on blackie can take it over from this file: read it, then the briefs in `briefs/`, then start.

## Where things stand

- The ledger (`mathlib-gap/ledger.tsv`; blocked rows with what blocks them in `.mathlib-gap/blocked.tsv`;
  `docs/mathlib-gap.md`) lists Mathlib declarations that the vocabulary does not mean yet. At `7d237c1` the
  vocabulary means **4633** declarations of Mathlib (3729 on the morning of 2026-12-09); the ledger has 4370 rows
  `open` (sayable now, possibly through a device), 3567 `skip` (Lean plumbing, duplicates of a reading; reason in
  `note`), 1157 `stuck` (a missing capability, named in `note`), 158 `done`; **29301** rows are blocked (a type the
  reader cannot bind yet). A done row whose entry the vocabulary now means leaves the ledger (it is covered).
- Devices (`DEVICES` in `scripts/mathlib_gap.py`): a type the reader does not bind is said through one it does:
  `subset` (substructures), `map` (bundled maps), `bijection`/`injection` (equivalences, embeddings), `member`
  (subtypes, units, ℝ≥0, ℕ+), `sets of subsets` (filters), `class` (quotients, `ZMod`, a.e. classes), `synonym`
  (opposites, order duals), `family` (bases), `isomorphism`, `adjunction`, `class of morphisms`, `class of
  objects`, `limit`, `fork`, `short complex`, `arrow` (category theory). Each has a comment saying how it is said.
- Category theory (small categories): functors, natural transformations, isomorphisms, the opposite category,
  classes of morphisms and objects, limits and colimits by their point, forks, short complexes; cochain
  complexes are in a checkpoint not yet in main (see "In flight"). Large concrete categories (`ModuleCat`,
  `TopCat`, `CommRingCat`, `Rep`, `SSet`, schemes) need a universe-polymorphic model: `Model.base : Nat → Type`
  (Leanify/Denote.lean) puts every type of an article in `Type`.
- Sorts built from types: polynomials (old), lists, multisets, formal power series (batch S).
- **Deferred**: since 2026-12-09 every integration ran `gate --quick` (tools, bundles, ModelsCheck, the new
  certificates and 12 random others). The full regression has not run since `44d4840`: all certificates and
  stage 5 (`bash scripts/ci.sh checks`, the 472 readings). Several reader changes went in since (functors, the
  opposite category, Greek letters in morphism signatures, the pairing of `$f\in W$`). **Run the full gate first
  on blackie** (`python3 scripts/mathlib_item.py gate --full`): an hour or two with many cores, and it records
  `.lake/gate-full.stamp`, the base of later incremental gates.

## The loop

1. **Lists.** `python3 scripts/agents/lists.py` writes `mathlib-gap/agents/lists/<group>.tsv`: the open rows by how
   they are said (`map`, `direct`, `isomorphism`, `subset`, `class`, `limit`, …), most used first.
   `--blocked` also counts the heads that block the most rows (`blocked-heads.tsv`): those are the next reader
   capabilities to build (a core agent per family, as batches U and S did).
2. **Agents.** One agent per list or per capability, each with a letter (used so far: A–Z except O; reuse none of
   X, Y, Z, U, S, T, which have open checkpoints, and prefix every new Lean name with the agent's letter followed by an
   upper-case letter), its own working tree, its own scratch directory. The brief is `briefs/AGENT_BRIEF.md` +
   `briefs/CORE_BRIEF.md` (all addenda) + the brief of its kind (`DEVICE_BRIEF.md`, `CT_BRIEF.md`,
   `SORTS_BRIEF.md`, `NEWDEV_BRIEF.md`) + `briefs/SPEED_ADDENDUM.md` (no full regression in an agent; batched Lean
   runs; checkpoints of 100–150 rows that end the agent's run; the main session integrates and resumes it).
   The templates in `templates/` are batch Z's generator library and a checkpoint of it: `lib_Z.py` (entries go to
   lists of their own, `def nounsZ1 : List Noun := [...]`, joined to the end of the segment's list with ` ++ `, at
   most 80 entries per list; constants to tables of 100), `gen_Z5.py`, `articles_Z5.py`, and batch Y's `apply.sh`.
3. **A checkpoint** (`<scratch>/ckpt-N/`) is applied by re-running its generator on the repository: `gen*.py` and
   `lib.py` (root from `LEANIFY_ROOT`, numbering from the file it writes to), `articles*.py` (test articles
   `tests/Gap…`, at most 20 claims each), `proofs/<Article>.Proofs.lean`, `done.tsv` / `skip.tsv` /
   `stuck.tsv` (or `done.txt`, `blocked.tsv`), `nonvocab.patch` (paths `leanify/...`: reader, scripts, docs,
   backlog), a note of what was checked.
4. **Integration** (the main session, one checkpoint or several at once):
   ```
   python3 scripts/agents/integ.py pre  <ckpt>     # patch + generator (repeat for each checkpoint, in order)
   lake build leanify glossary
   python3 scripts/agents/integ.py post <ckpt>     # articles, proofs, ledger marks (for each checkpoint)
   python3 scripts/mathlib_item.py gate --quick    # or the full gate when there is time
   lake exe mathlibgap leanify tests/ModelsCheck/Check.lean .mathlib-gap/leanify.jsonl   # after the gate built ModelsCheck
   python3 scripts/mathlib_gap.py --reuse          # the ledger, the blocked rows, docs/mathlib-gap.md
   python3 scripts/agents/integ.py marks <ckpt>    # again: rows that the new devices just opened
   git add -A && git commit
   ```
   `.mathlib-gap/mathlib.jsonl` (all of Mathlib's declarations) is current while `lake-manifest.json` is unchanged;
   only `leanify.jsonl` needs the step above.
5. **Pitfalls seen** (each cost a cycle):
   - a generator that appends ` ++ nounsX1` to the wrong list (the last list in the file instead of the segment's
     own list) makes Types.lean fail with `invalid {...} notation`: use `lib_Z.py`'s `sep`;
   - a list literal of more than about 450 entries hits the code generator's recursion limit: Types.lean has
     `set_option maxRecDepth 16384 in` before the SegA notion list; split long lists;
   - ModelsCheck catches a constant whose `Ty` does not fit its Lean meaning (`AEEqFun.const`): agents run the
     lines of their own constants (`lake exe glossary --models`, their lines under Check.lean's header) before a
     checkpoint;
   - a claim that main's reader does not read shifts the numbering of the proofs (`lemmas 12, claims 11`):
     drop the lemma and renumber, or regenerate the article;
   - patches against `mathlib-gap/backlog.md` fail once other sections were appended: append the section by hand;
   - two agents defining the same Lean name: prefix every new name with the agent's letter.

## Running it on blackie

- Native Windows or WSL2. Lean is `leanprover/lean4:v4.34.0` (elan); Mathlib's build is in `.lake/packages`.
  The scripts are Python 3 and bash; on native Windows run them from Git Bash, or use WSL (where `flock`, symlinks
  and the paths of the briefs behave as written).
- A working tree per agent: `git worktree add ../leanify-<letter>` and share Mathlib with a link instead of a
  copy (WSL: `ln -s <repo>/.lake/packages ../leanify-<letter>/.lake/packages`; Windows:
  `mklink /J ..\leanify-<letter>\.lake\packages <repo>\.lake\packages`). The first `lake build leanify glossary`
  in a new tree builds Leanify itself (minutes with many cores), not Mathlib.
- The briefs were written for the cloud machine (2 cores, 7 GB): read `/home/claude/leanify` as the repository,
  `/home/claude/wc/<x>` as the agent's working tree, `/tmp/agent-<letter>` as its scratch directory, `/tmp/probe/*.tsv`
  as `mathlib-gap/agents/lists/*.tsv`, and drop `flock /tmp/leanify-build.lock`: with 24 cores and 192 GB, eight
  to twelve agents can build at the same time (a Lean process that imports Mathlib takes 3–5 GB).

## In flight (cloud session, 2026-12-09 evening)

Agents and their lists when this was written; their next checkpoints come to `sandbox/handoff/` on blackie if the
work moves there (copy them into `<scratch>` paths of your choice; they apply with step 4):
- X — category rows said through limits, arrows and forks (`lists/limit*.tsv`, `arrow*.tsv`, `fork*.tsv`).
- Y — open rows that need no device (`lists/direct.tsv`), part 4.
- Z — category theory rows (functor properties, limits as objects), retrying rows stuck on natural transformations.
- U — category-theory mechanisms: functor categories as categories, products of categories, limits as objects,
  equivalences and adjunctions as data; checkpoint 5 (cochain complexes: `Let $K$ be a cochain complex in $C$`,
  `the object of $K$ in degree $n$`, the differential, exact in degree, acyclic) is in `sandbox/handoff/u5`.
- S — sorts built from types: Sym2, polynomials in several variables, finitely supported functions, extended
  numbers (ℝ≥0∞, ℕ∞, EReal), sums of types.
- T — the `partial bijection` device (checkpoint 3 in `sandbox/handoff/t3`), then the rest of the quotient rows.

## What blocks the most (2026-12-09)

`python3 scripts/agents/lists.py --blocked` gives the current table. The large groups: category theory over large
categories (about 6000 rows: a universe-polymorphic model), tensor products (about 500: a sort built from three
types), dependent families (`Sigma`, `DFinsupp`, `DirectSum`: about 400), polynomials in several variables and
power series in several variables, then a long tail of thousands of heads (manifolds, sheaves of modules, root
systems, first-order logic, bundles, Weierstrass curves, …), each 50–150 rows.
