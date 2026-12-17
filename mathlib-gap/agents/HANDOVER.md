# Handover: unblocking the blocked rows (stopped 2026-12-17)

The work was stopped because the credits ran out. This file says where everything is
and what to do next. The plan behind it is `mathlib-gap/agents/UNBLOCK_PLAN.md`.

## State of the branch `unblock`

`unblock` is at 32c56ca1 plus the commit of this file. It is clean and holds everything
that was integrated and checked. Nothing was pushed by an agent; `main` is untouched.
Reader version: 0.15.0.

Ledger (`mathlib-gap/ledger.tsv`, `.mathlib-gap/blocked.tsv`):

| | start of the work | now |
| --- | ---: | ---: |
| blocked | 24,882 | 15,119 |
| open | | 4,221 |
| done | | 856 |
| stuck | | 3,891 |
| skip | | 10,628 |
| covered declarations | 5,789 | 9,585 |

Last commits, newest first:

* 32c56ca1, 59266361: checkpoint 4 of JE and JF (integration 9)
* 0d294861, 5b1f17b6: checkpoint 4 of JB and JA (integration 8)
* 63ea73cf: reader 0.15.0 (adjectives of a noun's structure, objects and morphisms in
  words, unused hypotheses)
* b94ce4aa, 41d29d70: reader 0.14.0, the cheaper kernel audit

### Not verified on `unblock`

Each integration ran `ci.sh update`, `ci.sh checks`, the certificates of the new and
changed articles and of 30 to 60 older ones, and a sample of audits. Nobody ran:

* the whole `bash scripts/ci.sh`, `ci.sh proofs`, `reader`, `clean`, LaTeX;
* the certificates of all older articles on the final state (rule 12);
* most kernel audits, and any audit on Linux or the hosted runner;
* a proof that the hypotheses of the new claims hold together (`satisfiedK`), so no new
  result is *derived*.

Run these before `unblock` is merged into `main`.

## Work that is not in `unblock`

It is on local branches of agent worktrees under `.claude/worktrees/agent-<id>`. Each
branch ends in a commit "WIP at the stop of 2026-12-17" with whatever the agent had not
committed: treat that last commit as unfinished and unchecked. The checkpoints
(`sandbox/agents/<TAG>/ckpt-N/`: `NOTE.md`, generator, proofs, `done/skip/stuck.tsv`,
`nonvocab.patch`) and the reports are git-ignored: they exist only on this disk, in the
worktree. Do not remove the worktrees before the work is integrated. Do not delete through
the junctions `.lake/packages` in them.

| Tag | Subject | Worktree id, branch `worktree-agent-<id>` | Not integrated |
| --- | --- | --- | --- |
| JA | algebra | `af3f9e98dfc599b1c` | checkpoint 5 in progress (articles up to JA89), not handed back |
| JB | topology, analysis | `a4777ea0977e34c07` | checkpoint 5 in progress, not handed back |
| JC | combinatorics, order, logic | `a0e58d254edde6420` | checkpoint 4 committed (20193045), was auditing, not handed back |
| JD | categories | `a3859466242844cad` | checkpoint 4 in progress, much uncommitted until the WIP commit |
| JE | homological, simplicial | `ab6471783678dfd07` | checkpoint 5 in progress |
| JF | sites, algebraic geometry | `aba645ec74a380f68` | checkpoint 5 finished and handed back (d5c9b62a), checkpoint 6 in progress |
| RD | reader | `a36e36f8cd3a5cc4f` | 0.16.0 finished and handed back (2fb94c8f); item 5 in progress after it |
| G3 | kernel audit | `a31551cec403dea57` | follow-up on articles over 6 GB, not handed back |

Ready to integrate, in this order:

1. **Reader 0.16.0** (RD, commit 2fb94c8f exactly; later commits are item 5 and WIP). It
   reads `$R$-modules`, `a finitely generated $R$-module`, `$F$ is an equivalence`,
   `$F\downarrow G$`, `every object of $C$ is …`, several morphisms in one sentence, and
   refuses wrong group adjectives in `structures`/`math` (`nilpotent ring`,
   `simple module`). It withdraws `finite module` in `structures`. A merge was started and
   stopped half way; nothing of it is in `unblock`. The unfinished reader diff is in
   `sandbox/agents/MERGE-4/wip-Leanify.patch`; start the merge again from the commit.
   Expect conflicts in `Leanify/Library/Types.lean` (class numbers `K0 + 442`, `443`
   against JE's) and in generated files (regenerate them). Points to check: `compact
   group` is refused (is `compact topological group` still read?), the repair of the
   audit in `Meta.lean`/`Vocab.lean`, both new test articles need 6.9 and 8.1 GB.
2. **JF checkpoint 5** (d5c9b62a): 88 done, 86 skip, 74 stuck, articles `GapSortJF75`–`90`.
   It changes the shared filter `Segments.closedNouns` in `Leanify/Library/Types.lean`.
3. **JC checkpoint 4** (20193045), once its audits and its `NOTE.md` are complete.

## How an integration was done

One Opus agent at a time works in the main checkout. Its brief:

* read `AGENTS.md`, the last report (`sandbox/agents/INTEG-9.md`, `MERGE-3.md`) and the
  team's `NOTE.md`;
* apply the checkpoint with its generator (`scripts/agents/integ.py pre/post/marks`), not
  by merging the branch;
* `ci.sh update`, `ci.sh checks`; every changed line of an existing `check.txt` outside
  the team's own reworded articles is a regression until explained;
* build the new and changed articles and at least 30 older libraries: all claims
  verified, only `propext`, `Classical.choice`, `Quot.sound`;
* read 40 skips and 40 stuck rows against Mathlib, judge 20 claims, compare 12 done rows
  with their model definitions; do not take over wrong marks;
* audit at least six articles, update `tests/audit-costs.txt`;
* run `python scripts/mathlib_gap.py` once at the end (18 minutes; every call is a real
  run) and commit the ledger.

The agent then reports, and the commit, the clean tree, the ledger counts and one probe
are checked by hand. The instructions the teams had are `sandbox/agents/CKPT4.md`.

## What the integrations found, to keep in mind

* **Teams mark rows stuck too easily.** 25 of 100 (JA), 31 of 351 (JF) and 81 of 339 (JE)
  stuck marks were wrong and not taken over. A team has to try the sentence against the
  checker and quote the refusal before it marks a row stuck.
* **Junk values.** JE's `the vertex of $s$ with index $i$` counted the index modulo the
  number of vertices (fixed). Look for an index, degree or position that is silently
  reduced or defaulted.
* **A change of a shared line.** `Segments.closedNouns` was changed by JA, JB and JF. Each
  time compare all readings.
* **About 520 marks have no effect yet**, since their rows are still blocked.
* **202 rows are newly open**; most used: `SSet.skeletonOfMono`,
  `SSet.S.IsUniquelyCodimOneFace`, `Point.map`.
* `Pell.IsFundamental` counts as covered though no phrase reads it.

## Open problems

* **Audits over 6 GB** (the hosted runner): `GapSortJF48, 49, 50, 53, 59, 60, 65, 66, 67,
  70, 71, 73` (up to 8.2 GB), reworded `JF11`, `JF18`, `GapDeviceJE59`,
  `GapCategoryClasses62`, and older ones (`GapModules3` 10.2 GB, `GapDeviceX2` 14.5 GB,
  `GapOrder`, `GapTheories1`, `GapRingTheory3`, `VerbPhrases`, …). The peak is a sentence
  that binds a functor from or to a named category. JF's account: `Leanify/Doc.lean`
  tries the category-name reading last (JF `designs.md`, design 18). G3's last note,
  not checked: the main cost is 173,000 unfoldings of `Elab.largeCategory`, asked for
  every noun of the vocabulary by `CategoryNames.table`. G3's worktree has the
  measurements (`sandbox/agents/G3/`).
* **Reader designs that open the most rows**: a category given by a variable (JF design
  15, most of JF's stuck rows), types that depend on objects (JA R11), phrases that define
  a letter (`Let $S$ be the maximal sieve on $X$.`), functors named by a noun phrase, JC
  D14/D3, JD 11, JF 12, JA R5/R8, `Rep_K(G)`/`Act(G,C)`. `mathlib-gap/backlog.md` has the
  refused natural forms of every integration.
* **Stiff wording** in many team articles; the shorter forms that were tried are refused
  and listed in the backlog.
* 612 skips of the ledger have no note. About 740 model definitions take a category in
  `Type` only.

## Practical notes (this machine)

* Windows, Git Bash, 24 threads, 127 GB. `export PYTHONUTF8=1`; `python`, not `python3`:
  `PYTHON=$(which python) bash scripts/ci.sh checks`.
* Bulk agents ran on Opus. Commits stay local; the maintainer pushes.
* Planner: `python scripts/agents/unblock.py`; lists in
  `mathlib-gap/agents/lists/unblock-heads.tsv`.
