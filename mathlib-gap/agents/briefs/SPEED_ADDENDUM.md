# Speed addendum (2026-12-09, from the user: "stay time efficient and avoid the long ci checks, we can do that later")

This overrides the briefs wherever they ask for more checking.

- Do NOT run `bash scripts/ci.sh checks`, `mathlib_item.py gate` (any stage), full certificate builds of articles that are
  not yours, `lake build ModelsCheck` on the full Check.lean, or `glossary --bundles` over everything. The main session
  runs the regression later; say in REPORT.md what you did not check.
- Check your new meanings with one small scratch file (your new wrappers and a `#check`/`example` per new entry, the way
  ModelsCheck states them), in one Lean run per batch.
- Lean runs are the bottleneck (2 cores, one global lock, five agents): batch them. One `#check @Name` file per batch of
  rows (50-150 rows), one `lake build` of Types/TypesModel + glossary per batch, one `lake build` of all your new test
  articles per batch. Never a Lean run per row. Use `flock -w 7200 /tmp/leanify-build.lock` so you queue instead of failing.
- Throughput over polish: aim for 100-150 rows per checkpoint. Thin claims are fine where the row is a definition (say the
  definition's defining property when one exists, `If P, then P` style only as a last resort, and count those in the
  report). Skip rows that are Lean plumbing with a one-line reason instead of fighting them.
- After each checkpoint of about 100-150 rows: write /tmp/agent-<letter>/ckpt-N/ (complete and independently applicable:
  nonvocab.patch with `leanify/...` paths, gen.py + lib.py, articles.py, proofs/, the done/skip/stuck lists, a short
  NOTE.md), then END your run with a 5-line report (rows done/skip/stuck, articles, what is unverified). The main session
  integrates the checkpoint and resumes you; you then continue from where you stopped. Delete scratch build outputs you no
  longer need: the disk has about 2 GB free for everyone.
- The machine restarted on 2026-12-09: background commands you had running were killed. Check the state of your copy
  (what built, what did not) before you go on; do not redo finished work.
