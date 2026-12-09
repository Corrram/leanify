# Local addendum (blackie, from 2026-12-09): read this after the other briefs; it overrides them where they differ

The briefs were written for a cloud machine. On blackie they translate as follows.

## Paths
- The repository (main session; READ ONLY for you, except your own folder under `sandbox/agents/`):
  `C:/Users/admin/Documents/repositories/leanify` (Git Bash: `/c/Users/admin/Documents/repositories/leanify`). It stands
  for `/home/claude/leanify` in the briefs.
- Your working tree: `C:/Users/admin/Documents/repositories/leanify-<TAG>` (a git worktree on branch `agent/<TAG>`).
  It stands for `/home/claude/wc/<x>`. `.lake/packages` is a junction to the shared Mathlib; the tools
  (`leanify`, `glossary`) are already built there. It has git: you may commit to your own branch (useful as save
  points), never push, never touch another branch or worktree.
- Your scratch directory and checkpoints: `<repository>/sandbox/agents/<TAG>/` (stands for `/tmp/agent-<letter>/`;
  checkpoints are `sandbox/agents/<TAG>/ckpt-N/`). Your rows: `sandbox/agents/<TAG>/rows.tsv` (ledger columns).
  `/tmp/probe/*.tsv` are `mathlib-gap/agents/lists/*.tsv`; `/tmp/probe/lib.py` and the generators are
  `mathlib-gap/agents/templates/` (`lib_Z.py`, `gen_Z5.py`, `articles_Z5.py`): copy them into your scratch directory.
- The raw Mathlib data (`.mathlib-gap/mathlib.jsonl`, `leanify.jsonl`, `blocked.tsv`) is in the repository's
  `.mathlib-gap/` once the main session has regenerated it; copy it into your tree if you need it.

## Shell and tools
- Native Windows, Git Bash. Use `python` (`python3` is a Microsoft Store stub) and ALWAYS `export PYTHONUTF8=1`
  (the template library reads Types.lean without an encoding). Files you write from Python: `newline='\n'` (the
  repository is LF; the templates already do this).
- `lake`, `lean` are on the PATH (elan). No `flock`: drop it. 32 cores, 192 GB, shared by about eight agents and the
  main session: run at most ONE Lean or lake process of your own at a time, and batch as the speed addendum says.
  Lake starts one Lean per core, each committing about 7 GB: ALWAYS `export LEAN_NUM_THREADS=4` before `lake`
  (it caps the parallel jobs; 32 jobs of one build nearly exhausted the commit limit).
- Never `lake update`, `lake exe cache`, or write into `.lake/packages`. If `lake build` reports a lock or a
  half-written Mathlib file (another tree building the same module), wait a minute and retry. Under load Windows
  sometimes fails a read (`failed to read file '…olean.private'` of a file that exists): retry once before
  looking for a cause.
- Patches: make `nonvocab.patch` with `git diff <base commit> -- <files>` in your worktree (paths `a/…`, `b/…`; it
  applies with `patch -p1` at the repository root, which is what `scripts/agents/integ.py pre` does). List only files
  that the generator does not write (reader, scripts, docs, backlog). Never include Types.lean / TypesModel.lean
  lines that your generator produces.

## Checks you run (the speed addendum holds; these are cheap and catch what cost a cycle before)
- `lake build leanify glossary` after the generator; `lake exe glossary --bundles` (seconds: no phrase of two fields
  with several meanings).
- **Phrase collisions inside the field `types`**: before using a phrase, grep it in Types.lean of your tree. A notion
  and a modifier with the same words (`equalizer of $v$ and $v$` was both) make older articles lose claims, and only
  the full gate notices. Also re-check (`.lake/build/bin/leanify check tests/X/article.tex $(cat tests/X/check.args)`
  against `tests/X/check.txt`) the existing test articles that use words of your new phrases (grep tests/*/article.tex).
- Your ModelsCheck lines (`lake exe glossary --models`, your constants' lines under Check.lean's header,
  `lake env lean` on that file), and `lake build` of your own test articles.

## Checkpoints and the end of a run
- A checkpoint every 100-150 rows (or one working capability), complete and independently applicable, as the speed
  addendum says, in `sandbox/agents/<TAG>/ckpt-N/` with NOTE.md (what it adds, what was checked, the base commit).
  Then END your run with a short report. The main session integrates it and resumes you with a message.
- New Lean names (wrappers, `def nouns…` lists, test articles) carry your TAG (two letters): `Leanify.Types.<TAG>Foo`,
  `nouns<TAG>1`, `tests/Gap…<TAG>1`. Grep a name before you add it.
