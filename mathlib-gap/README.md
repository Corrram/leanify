# The ledger of what Mathlib has and the vocabulary does not

`ledger.tsv` has one row for every object of Mathlib (a definition, structure, class or
inductive type of its mathematical folders) that the vocabulary does not mean yet and that
can be added with what the core reads today. The counts, what blocks the rest and the first
rows are in [docs/mathlib-gap.md](../docs/mathlib-gap.md).

Both files are written by

    python scripts/mathlib_gap.py            # builds and runs `lake exe mathlibgap`, then joins
    python scripts/mathlib_gap.py --reuse    # joins the raw data of the last run again

The run needs every module of Mathlib compiled (`lake exe cache get` gives them; the build of
Leanify alone compiles about half), loads Mathlib once (about 6 minutes and 3 GB of memory)
and keeps its raw data in `.mathlib-gap/` (not committed), with the blocked rows in
`.mathlib-gap/blocked.tsv`.

## Columns

| Column | What it is |
| --- | --- |
| `rank` | the order of work among the open rows |
| `status` | `open`; or what work on the row recorded: `done` (added, until the next run counts it as covered), `stuck` (tried; `note` says why), `skip` (not worth a phrase: technical, or read already in other words; `note` says which) |
| `shape` | `class-prop`, `class-data`, `pred`, `func` or `method` (docs/mathlib-gap.md says how each is added) |
| `name` | the Mathlib declaration |
| `note` | what work on the row recorded |
| `phrase`, `curated` | its English name in Mathlib's lists, and which list (`undergrad`, `overview`) |
| `uses` | how many statements and definitions of Mathlib mention it |
| `classes` | the classes it asks for (`[TopologicalSpace X]`) |
| `classes_missing` | the ones the vocabulary does not give yet: add those rows first |
| `needs` | (blocked rows only) the types that the core does not read |
| `neighbour`, `field` | the nearest object that the vocabulary means (same module, else same folder) and its field: the example to copy |
| `sig`, `doc` | its type and the first paragraph of its docstring (both cut at 200 characters) |
| `module` | where Mathlib declares it |

A new run keeps `done`, `stuck`, `skip` and `note`; a row that the vocabulary now means leaves
the ledger, and a row that a change of the core unblocks enters it as `open`.
