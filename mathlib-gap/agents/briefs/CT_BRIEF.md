# Brief: category theory as a reader capability (wave 2 of full Mathlib support)

Read /tmp/probe/CORE_BRIEF.md (all addenda) and /tmp/probe/AGENT_BRIEF.md first; their rules hold (own working copy,
`flock /tmp/leanify-build.lock` with a timeout around EVERY lake/lean run, generator from LEANIFY_ROOT, nonvocab.patch
for everything that is not generated vocabulary, proofs copied, REPORT.md kept up to date while you work, no writes to
/home/claude/leanify). The regression line is now "472 of 472 readings unchanged" (not 428). The machine has 2 cores and
7 GB, shared with three other agents (the device wave): keep builds few and batched, never run two Lean processes at once.
Disk is tight (about 3.5 GB free in all): delete scratch you no longer need.

## Why
The ledger (mathlib-gap/ledger.tsv; blocked rows with what blocks them in .mathlib-gap/blocked.tsv) has 34,191 blocked
Mathlib declarations. 15,867 of them need only category-theoretic types the core cannot bind; 9,914 of those need no large
concrete category (`ModuleCat`, `TopCat`, `CommRingCat`, `Rep`, `SSet`, …), and 2,841 of those have 10 or more uses.
Category theory is the largest single family left between Leanify and Mathlib.
- /tmp/probe/ct_rows.tsv: the 15,867 rows (name, uses, `large` flag, needs, shape, sig, doc, module), by uses.
- /tmp/probe/ct_heads.tsv: the heads among the small rows, with how many rows need each (all / as the only head).
- /tmp/probe/ct_greedy.txt: the order in which making heads readable unblocks the most rows (Functor +561 rows alone,
  Iso +527, Opposite +206, MorphismProperty +164, ShortComplex +123, HomologicalComplex +113, ObjectProperty +113,
  ComplexShape +105, Adjunction +87, Equivalence +86, …, Cone/Cocone/IsLimit/IsColimit/WalkingParallelPair ≈ +580).

## What exists (branch dependent-types)
Read mathlib-gap/backlog.md section "Indexed sorts: categories" and what follows it, then SegA4 in
Leanify/Library/Types.lean (search `categories:`) and `SmallCategory` / `ArrowsOf` / `HomOf` in TypesModel.lean, and
tests/GapCategories, GapCategoryObjects*. A category of the article is a small category (`C : Type`,
`Leanify.Types.SmallCategory C` extending `Category.{0,0} C`); its morphisms are a sort indexed by source and target
(`ArrowsOf C`, guards `source`/`target`, constants of role `indexed`), translated to binders at `X ⟶ Y`
(`Translate.guardType`). The ledger generator treats `Quiver.Hom` as readable (scripts/mathlib_gap.py, READABLE).

## The capability, in this order (each step: design, implement, certify a few claims, update the generator, checkpoint)
1. Functors between two categories of the article: `Let $F\colon C\to D$ be a functor` (a sort built from two categories,
   like a type of pairs, or an indexed sort over categories: your design), `F(X)` / `F(f)` on objects and morphisms
   (`F.obj`, `F.map`), composition and identity functors, and the properties of a functor (full, faithful, essentially
   surjective, an equivalence, preserves …). Lean meaning `C ⥤ D`.
2. Isomorphisms of objects (`X ≅ Y`): prefer a device through a morphism with `IsIso` (`∃ e : X ≅ Y, e.hom = f`) over
   a new sort, if that covers the rows; the same for isomorphisms of functors once natural transformations exist.
3. The opposite category (`C^{\mathrm{op}}`, `op`, `unop`): a category built from one (an instance of the Leanify class on
   `Cᵒᵖ`).
4. Classes of morphisms and of objects (`MorphismProperty C`, `ObjectProperty C`): sets of morphisms / objects, through
   the subset device.
5. Natural transformations between two functors (an indexed sort over functors; components `α_X`), isomorphisms of
   functors, equivalences and adjunctions of categories (as properties or devices: `Nonempty (F ⊣ G)`, `G.IsEquivalence`).
6. Cones, cocones, limits and colimits of a functor from a small index category, and the index shapes Mathlib uses
   (`Discrete`, `WalkingParallelPair`, `WalkingPair`, `WalkingSpan`, `WalkingCospan`): whatever reads them with the
   least machinery (a fork is a pair of parallel morphisms and a morphism; `IsLimit c` is a property up to `Nonempty`).
7. Then, as far as time allows: `Arrow`, `Over`, `Under`, `Comma`, structured arrows; complexes (`ComplexShape`,
   `HomologicalComplex`, `ShortComplex`, chain and cochain complexes) over a category of the article.
Large concrete categories are out of reach while `Model.base : Nat → Type` (Leanify/Denote.lean): do not implement them;
write in REPORT.md what a universe-polymorphic model would cost (which files, which invariants), as a design note.

## Rules for this core work
- A reader change must be conservative: readings of the existing 472 checked articles unchanged (`bash scripts/ci.sh
  checks`), `glossary --bundles`, ModelsCheck and your articles build. If a step needs a redesign of `Ty`, stop that step,
  write the design and its cost in REPORT.md, and go on with the next step that does not need it.
- New Lean names start with `U` after the namespace (`Leanify.Types.UFunctorOf`); test articles are GapCatU1, GapCatU2, …
  (20 claims or fewer each); your directory is /tmp/agent-u/, batch tag `bU`.
- After each step that works, update scripts/mathlib_gap.py (READABLE, or DEVICES with a `via:` device) so that the heads
  it makes readable stop blocking rows, and measure: copy-free regeneration in your copy is
  `lake exe mathlibgap leanify tests/ModelsCheck/Check.lean .mathlib-gap/leanify.jsonl` (after regenerating
  tests/ModelsCheck/Check.lean with `lake exe glossary --models`, as the gate's stage 3 does) then
  `python3 scripts/mathlib_gap.py --reuse`; report the open/blocked counts before and after.
- Checkpoints: after steps 1–3 (and again after each later step that works) leave a complete, independently applicable
  delivery in /tmp/agent-u/ckpt-N/: nonvocab.patch (reader, TypesModel helpers that are not generated, scripts, docs;
  `leanify/...` paths, against /home/claude/leanify as it is when you make it), gen.py + lib.py (re-runnable, numbering
  from the open segment at run time), articles.py, proofs/, uN.json (rows done), and a note in REPORT.md with the exact
  regression lines. The main session integrates checkpoints while you go on; keep later checkpoints cumulative or say
  exactly what they add.
- Rows: once a step works, add the most-used rows it unlocks (from /tmp/probe/ct_rows.tsv, `large` empty) with phrases an
  article would use and certified claims, mechanically where you can (a template per kind of row, signatures from batched
  `#check @Name` files). Skip, with a one-line reason, rows that only exist as Lean plumbing (`…_aux`, `…Struct`,
  coherence data that no article names).
- Finish with a short summary: what is read now (sentences), the mechanisms and why they are sound, rows unblocked per
  step (ledger counts), rows done / skipped / stuck, the checkpoints, and everything unverified.
