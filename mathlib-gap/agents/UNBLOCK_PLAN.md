# Unblocking the blocked rows: the plan

Written 2026-12-15. The numbers are from `python scripts/mathlib_gap.py` of that day and
`python scripts/agents/unblock.py`, which writes the work lists
(`mathlib-gap/agents/lists/unblock-heads.tsv`, `unblock-rows-<stage>.tsv`; not committed).

## Where things stand

26791 rows are blocked: 20887 objects (functions, properties, classes) that name a type the
reader does not read, and 5904 types and fields of types. A *head* is such a type. 2640 heads
block the objects; 70% of the objects miss one head only.

## The stages

Every head has one stage. A row belongs to the last stage of its heads.

| Stage | Heads | Rows | Rows used 10 times or more | What is done |
| --- | ---: | ---: | ---: | --- |
| gate | | | | The audit of a `types` article fits CI (below). Nothing that adds vocabulary starts before it passes. |
| skip | 178 | 1713 | 215 | Lean's data structures (`Ordnode`, `Stream'`, `Num`, `Bool`) and encodings (`WalkingPair`, `Discrete`): the rows are screened and marked `skip` with the reason. No type is built. |
| devices | 107 | 1791 | 286 | Bundled maps (`LatticeHom`, `MulActionHom`) and data that says a property holds (`IsTerminal`, `PullbackCone`, `FullyFaithful`): added to `DEVICES` of `scripts/mathlib_gap.py`. No reader change. |
| curated | 75 | 1568 | 541 | The types that block a row of Mathlib's undergraduate list or overview (affine subspaces, dual spaces, rational functions, representations, ordinals, cardinals, distributions, manifolds). 40 curated rows open. |
| round 1 | 227 | 4622 | 1334 | Types built from at most two types (`MonoidAlgebra`, `Matroid`, `ModuleCat`): a sort of the vocabulary, as `list` and `multiset` are. |
| round 2 | 129 | 2858 | 708 | Types that depend on an object the reader reads (paths from `x` to `y`, walks of a graph, sheaves on a space): one mechanism, built once (pilot), then data. |
| round 3 | 78 | 1560 | 373 | Types of three types, or over a type of rounds 1 and 2 (root pairings, sheaves on a site). |
| tail | 1850 | 6775 | 469 | Not planned: a head that blocks fewer than 10 rows, or no row that is used 10 times. |

If every head lands, 14112 rows leave the blocked group. Heads will fail: with 80% of round 1,
60% of round 2 and 35% of round 3 (assumed, not measured), about 9000 to 10000 rows leave it,
1700 of them as `skip`. A type that is read also leaves, with its fields.

Within a stage an agent works on the rows that Mathlib uses 10 times or more, most used first
(3242 rows in all). The other rows of an opened head stay `open` in the ledger: they are
screened later, and about half of them will be `skip`.

## The teams

By the module of the head (`unblock-heads.tsv`, column `team`):

Heads, and in brackets the rows used 10 times or more:

| Team | Subject | devices | curated | round 1 | round 2 | round 3 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | algebra, number theory, linear algebra | 37 (74) | 25 (124) | 57 (347) | 26 (86) | 26 (106) |
| B | topology, geometry, analysis, measure | 15 (41) | 30 (188) | 40 (191) | 17 (78) | 6 (42) |
| C | combinatorics, order, logic, sets | 21 (39) | 13 (166) | 36 (192) | 14 (100) | 6 (32) |
| D | categories, limits, monoidal | 14 (46) | 3 (17) | 49 (241) | 35 (189) | 11 (55) |
| E | homological algebra, simplicial sets | 8 (70) | 1 (17) | 23 (190) | 24 (128) | 12 (40) |
| F | concrete categories, sites, algebraic geometry | 12 (16) | 3 (29) | 22 (173) | 13 (127) | 17 (98) |

Order of work:

1. **Gate** (two agents): G1, the audit of an article of the field `types` fits CI (below);
   G2, the screening of the stage `skip`.
2. **Devices and curated** (five agents, after G1): the devices of A to C and of D to F (two
   agents); the curated heads of A, B and C (three agents; the seven curated heads of D to F go
   to round 1).
3. **The pilot of round 2** (one agent, beside step 2): one mechanism for a type that depends
   on an object, shown on `SimpleGraph.Walk`, `Path` and `List.Vector`. It changes
   `Leanify/Translate.lean`, which is trusted for claims about bound types: every new form of
   statement gets a statement written by hand to compare with (`tests/Types/Statements.lean`).
4. **Round 1, round 2, round 3** (six agents each, teams A to F), one after the other.
5. The capability *sets of maps as types* of the stuck rows runs beside round 1: 7039 of the
   rows that open also pass through a device, and those are the rows that got stuck before.

## CI stays feasible

What CI does today (`.github/workflows/lean.yml`, `scripts/ci.sh`):

- **build**: two jobs. A change of the vocabulary rebuilds every article (they import the
  checker): about 11 hours of processor time for 330 articles.
- **read**: every `check.txt`, one job.
- **audit**: nine jobs of at most 240 minutes on hosted runners (15 GB: two audits at a time
  with 6 GB each). An audit that needs more is named and left out. An article of the field
  `types` without a line in `tests/audit-costs.txt` is planned at the largest cost known.

Measured on 2026-12-15 (`leanify audit`, this machine, `LEAN_NUM_THREADS=4`, the peak read
every five seconds):

| Article | Claims | Seconds | Peak |
| --- | ---: | ---: | ---: |
| `tests/GapCatU8` | 6 | 445 | 8.1 GB |
| `tests/GapSortKN1` | 20 | 508 | 14.9 GB |
| `tests/GapMonMO1` | 12 | 2188 | 99.2 GB |

So no article of the field `types` is audited on a hosted runner today, not even the smallest:
the 305 of them are named and left out, and the run is green. The audit of these articles is
the part of CI that is not feasible now, before a single row is unblocked. More entries in
`types` make it worse for all 305.

**The gate G1** therefore comes before everything else, and it is work on the checker, not on
the ledger:

1. Measure every article of the field `types` here (127 GB; the big ones one at a time) and
   write the lines into `tests/audit-costs.txt`.
2. Find what the memory is spent on (`leanify.timing`, `Elab.async false`): the vocabulary
   literal (`Foo.vocabValue`; `tests/Default` went from 5.4 to 14.9 GB with it), the step that
   binds the types, the entries about pairs of types (AGENTS.md: still to do).
3. Bring it down. The target: an article of at most 20 claims and 6 bound types is audited in
   less than 6 GB. Candidates, in the order of what they promise: a subject field of its own
   per article group, so that an article reads the entries of its subject and not all of
   `types`; the entries about pairs read only for types that a sentence uses together; the
   literal of the vocabulary restricted to the fields the article names.
4. If the target cannot be met: say what size can be, and the maintainer decides between a
   larger runner (`AUDIT_RUNNER`) and auditing these articles on this machine every night.

G1 passes when the target of step 3 holds for a new subject field with ten entries, `bash
scripts/ci.sh checks` reports every reading unchanged, and the Lean statements of the old
articles are the same (rule 12). No stage after the gate starts before that, except the
screening G2, which adds nothing to the vocabulary.

Rules for the work after the gate:

1. **A subject gets a field of its own** that builds on `types` (`Fields.includes`), in a
   module of its own (`Leanify/Library/Types<Subject>.lean`). The vocabulary of the articles
   that name `types` does not change: their readings, statements and audit keys stay
   (rule 12 of AGENTS.md), and no audit is repeated for them.
2. **A test article is small**: at most 20 claims and at most 6 bound types (the cost of an
   audit grows with the square of the bound types).
3. **Every new article is audited where it is made**, and its line goes into
   `tests/audit-costs.txt` with it. An article over the target of the gate is split before it
   is merged.
4. **One branch, one pull request per stage.** The checkpoints are put together on the branch
   `unblock`; `main` gets one merge per stage, so the full build and the full audit run once
   per stage, not once per checkpoint.
5. **The build gets a third job** (`BUILD_SHARD=K/3`) when a build job takes more than three
   hours. Expected: 50 to 80 new articles (one for about 20 entries), 20 to 25% more than now.

## The agents

Each agent is a subagent on Opus (`model: "opus"`), in a git worktree of its own. Its brief
is this file, `briefs/AGENT_BRIEF.md`, `briefs/CORE_BRIEF.md`, `briefs/LOCAL_ADDENDUM.md`
(paths of this machine), the brief of its kind (`DEVICE_BRIEF.md`, `SORTS_BRIEF.md`,
`CT_BRIEF.md`) and its rows (`unblock-rows-<stage>.tsv`, its team).

- At most six agents at a time, each with `LEAN_NUM_THREADS=2`.
- A checkpoint is 100 to 150 rows, as before (`HANDOFF.md`, the loop). The agent writes its
  report into its checkpoint and answers with five lines.
- An integrator, also a subagent on Opus, applies the checkpoints on the branch `unblock`
  (`scripts/agents/integ.py`), runs the quick gate, and regenerates the ledger.
- The full gate (`bash scripts/ci.sh`) and the audits of the new articles run at the end of a
  stage. Nothing is pushed: the maintainer pushes.

## Update 2026-12-15, after the screening G2

The stage `skip` is done: 1909 rows are `skip` in the ledger (1534 of the stage, 375 that
need one of 17 more types, among them `AList` and `Finmap`). 24882 rows are blocked. The 42
types that the screening kept (`Bool` as a two-point set, `Stream'.Seq`, words of a free
group, formal languages) are planned as types like the others. The stages now:

| Stage | Heads | Rows | Rows used 10 times or more |
| --- | ---: | ---: | ---: |
| devices | 107 | 1660 | 276 |
| curated | 89 | 1542 | 540 |
| round 1 | 229 | 4685 | 1347 |
| round 2 | 124 | 2776 | 694 |
| round 3 | 75 | 1465 | 337 |
| tail | 1916 | 6924 | 481 |

Wave 1 (devices, two agents `VA`, `VD`; curated, three agents `QA`, `QB`, `QC`) started
beside the gate G1, at the maintainer's word. Its entries go into lists of their own in the
field `types` (`nounsVA1`, …), as the batches before did. They move to subject fields when G1
has fixed how such a field is made (rule 1 above). The pilot of round 2 waits for G1: both
change the reader.
