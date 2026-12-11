# Brief: a core capability for the leanify reader, developed in your OWN working copy

leanify (LaTeX -> Lean) lives at /home/claude/leanify. You do NOT touch that directory. You work in your own full copy named in
your prompt (/home/claude/wc/wN; `.lake/packages` is a symlink to the shared Mathlib - never write there, never run `lake update`
or `lake exe cache`). There is no git in the copy; your deliverable is a patch made with
  cd /home/claude && diff -ruN --exclude=.lake leanify wc/wN > /tmp/agent-<letter>/core.patch
Machine: 2 cores, 7 GB. Serialise every `lake build` with `flock /tmp/leanify-build.lock` and a timeout, e.g.
  cd /home/claude/wc/wN && export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH && timeout 1500 flock /tmp/leanify-build.lock lake build leanify glossary
(Doc.lean is large: a rebuild of the tools takes 5-15 minutes; plan your edits, do not rebuild for every line.)

## Orientation
- Leanify/Doc.lean (reader: `nounPhrase` and its binders around the comments "a relation between the elements of two types",
  "a family of objects of a noun indexed by", `usedBinders`), Leanify/Elab.lean (`ensureMaps`, `ensureMapFamily`, `addClaim`/`closeTypes`,
  `instancesFor`), Leanify/Translate.lean (`needsFirst`, statements in Lean), Leanify/Library/Types.lean (vocabulary of field `types`;
  open segment `namespace SegA` at the end; helpers P, Q, SP, PQ, cls, clsOver, k1/kk1, kind, kindOver, kindRel),
  Leanify/Library/TypesModel.lean (Lean meanings), mathlib-gap/backlog.md (END: what is known not to be read and why),
  docs/writing.md, tests/Gap*/ (article.tex, check.txt = expected reading, Proofs.lean).
- Try a sentence: write an article in /tmp/agent-<letter>/ (copy the preamble of tests/GapMapSets/article.tex) and run
  cd /home/claude/wc/wN && .lake/build/bin/leanify check /tmp/agent-<letter>/t.tex --vocab types
  A claim is only good if its Lean statement elaborates: the real test is a test article in your copy:
  python3 scripts/mathlib_item.py article new NAME --region SegA --title T --desc D ; article add NAME LABEL 'SENTENCE' 'TACTICS' ;
  article refresh NAME ; then `lake build NAME` (under the flock). See tests/GapMapSets for the files this creates.
- Regression gate you must pass in your copy before delivering: `bash scripts/ci.sh checks` must end with
  "428 of 428 readings unchanged" (it takes several minutes), and `lake build ModelsCheck` must succeed if you touched the vocabulary
  (regenerate it first as scripts/mathlib_item.py's gate does in stages 2-3: read that function).

## Deliverables in /tmp/agent-<letter>/
core.patch (see above), REPORT.md (or your final message): what was wrong, what you changed and why it is safe, the test article
name(s) you added, exact output lines of the regression checks, which ledger rows (mathlib-gap/ledger.tsv, status `stuck`) the
capability now makes sayable and which of them you actually added with a certified test claim, and everything you could NOT verify.
Small, well-understood changes are better than broad ones. If the capability turns out to need a redesign, stop and report the
diagnosis instead of forcing it.

## Addendum for round 4 (rows, not one capability)
- You get a TSV of ledger rows (columns as in mathlib-gap/ledger.tsv: 2 status, 4 name, 5 note, 8 uses, 14 sig, 16 module).
  Earlier rounds already took everything that was easy; what is left needs thought per row. Read the END of mathlib-gap/backlog.md
  first (rules for entries of two types: which pair, `[Q, P]`, the fit rule, when a map is needed; what the reader now reads: measures
  as objects, sets of maps, two nouns `over`, relations of three types) and /tmp/probe/AGENT_BRIEF.md (conventions, phrase pitfalls).
- For every row: an entry with a CERTIFIED test claim in a new test article of your copy, or `skip: reason` (auxiliary term,
  implementation device, no prose name, duplicate), or `blocked: capability`. Small reader changes are allowed when the cause is
  clear and the regression checks pass; say exactly what you changed.
- Another agent works on other rows in another copy at the same time, and both of you append constants to the same positional
  table. Therefore ALL your vocabulary additions (classes, constants, phrases, wrappers, imports) must be produced by one re-runnable
  generator /tmp/agent-<letter>/gen.py in the style of /tmp/probe/gen19.py using a copy of /tmp/probe/lib.py whose root directory is
  a variable (R), so that the main session can run it again on a different base state where the free numbers differ: never write
  literal `C0 + n` / `K0 + n` of your own entries anywhere except through the generator. Your test articles are then created from
  the claims list of the generator (lib.articles). Deliver: gen.py + lib copy; nonvocab.patch (reader changes, docs, anything that
  is not generated), made with `diff -ruN --exclude=.lake --exclude=.git` on just those files; the list of ledger names done / skip
  (with reasons) / blocked in REPORT.md in a table whose status cell starts with `drafted`, `skip:` or `blocked:`; and the Proofs.lean
  of each test article (copy them to /tmp/agent-<letter>/proofs/NAME.Proofs.lean) since tactics that are more than rfl/assumption
  must survive the re-run.
- Disk is tight (about 4 GB free): build only the tools, ModelsCheck and your own articles. Mathlib modules without `.olean.private`
  get built by `lake build` into the shared packages directory when imported from TypesModel - that is allowed here (it is the one
  exception to "never write to .lake/packages"), but only through a normal `lake build` under the flock.

## Addendum for round 5 (one reader capability per agent)
- The remaining rows are in /tmp/probe/r5.tsv (162 stuck + 15 open). Each has a diagnosis from round 4 in /tmp/agent-j/REPORT.md or
  /tmp/agent-k/REPORT.md (status cell `blocked: …`), older ones in /tmp/agent-d/REPORT.md. You are given ONE capability; first collect
  the rows whose diagnosis names it (list them at the top of your REPORT.md), then design the smallest reader/vocabulary change that
  makes them sayable, implement it in your copy, and add entries with CERTIFIED test claims for the rows it unlocks.
- All rules of the round-4 addendum hold: vocabulary only through a re-runnable generator (take /tmp/agent-k/lib.py as your lib: root
  from LEANIFY_ROOT, articles with their own vocabulary; /tmp/agent-k/gen.py, articles.py, cycle.sh, regen.sh show a full cycle),
  nonvocab.patch for reader changes/docs (made with `diff -ruN` on just those files against /home/claude/leanify, file names as
  `leanify/...` on both sides so that `patch -p1` applies in the repo; never leave *.orig / *.rej files), Proofs.lean copies in
  /tmp/agent-<letter>/proofs/, REPORT.md kept up to date while you work (a restart may cut you off), regression checks
  (`glossary --bundles`, ModelsCheck, your articles, `bash scripts/ci.sh checks` = 428 of 428 readings unchanged).
- A reader change must be conservative: it may only act where a sentence was not read before, or you must show that the readings and
  the vocabulary state of existing articles are unchanged. If the capability needs a redesign of the type language (`Ty`), stop early
  and report the design with its cost instead of forcing it; a partial but sound capability (a restricted form that covers most rows)
  is better than a broad fragile one. Say plainly in the report which rows are covered only in a special case.

## Addendum for round 6 (the last 94 rows)
- Rows: /tmp/probe/r6.tsv (stuck + open). Diagnoses of earlier rounds: /tmp/agent-{j,k,l,m,n}/REPORT.md (`blocked:` cells) and the end
  of mathlib-gap/backlog.md, which also lists what the reader reads since round 5: entries without a type (`Segments.closedMods`,
  `closedNotions`, `closedNouns`: numbers-only entries ARE readable in the field `types` now, see tests/GapRoundFourB*), families of
  types as one fibred type (`TypeFamilyOf`, tests/GapDependentFamilies*), rectangular / real / integer matrices and tuples as maps of a
  finite index set (tests/GapTuplesMatrices*), entries of four types and product types through the class `Pairs` (tests/GapMoreBinders*),
  one class naming two other types, `vocab={types,complex}` articles for complex numbers (tests/GapRoundFourB5, GapTuplesMatrices3).
- Take as lib /tmp/agent-n/lib.py (root from LEANIFY_ROOT; articles.py, regen.sh, cycle.sh of /tmp/agent-n show the cycle). Use wrapper
  and class names that are unlikely to clash with another agent's: prefix every new Lean name in TypesModel.lean with your batch tag
  letter (e.g. `Leanify.Types.PNatCountOf` for agent P) - two agents of round 5 chose the same names.
- Performance matters: `Vocab` instancing that copies the vocabulary per call made the gate 2x slower last round. Anything you add to
  `Elab.ensureMaps`-like paths must collect into `Vocab.emptiedFor` / `withInstancesOf` (see `foursAt`), and you must time
  `lake build GapCategories` (touch tests/GapCategories/Compiled.lean first) before and after a reader change and report both numbers.
- Every row ends as: certified entry, `skip: reason`, or `blocked: capability` with a concrete design sketch of what it would take.
  For a whole theory (manifolds, model theory, …) a minimal honest vocabulary (the binder noun for its basic object plus the rows'
  entries) is in scope if Mathlib's objects can be bound as types/classes of the article; structures as objects (`BoundingSieve`,
  `RootPairing`, a first-order `Language`) may be bound like `simple graph on $V$` / `measure on $X$` (a type constructor with a
  noun), which was how measures became objects.
