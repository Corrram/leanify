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

## Adding a row

    python scripts/mathlib_item.py next -n 10 [--shape pred] [--curated]   # the rows to take
    python scripts/mathlib_item.py card NAME     # row, neighbour's entries, recipe of its shape
    python scripts/mathlib_item.py try FIELD 'Let $X$ be ... Then ...'     # how a sentence is read
    python scripts/mathlib_item.py gate --fast   # one report: build, phrases, models, test article
    python scripts/mathlib_item.py gate          # and every other expected output unchanged
    python scripts/mathlib_item.py mark NAME done|stuck|skip "note"

The recipe of each shape is printed by `card`; the entries are the ones of the first batch in
`Leanify/Library/Types.lean` (classes 134–153, constants 129–143) and `Hyperbolic.lean`,
`Complex.lean`, `Combinatorics.lean`, the tests in `tests/GapTypes` and `tests/GapNumbers`.

A test article of the field `types` stays small (about 40 claims): the kernel's audit of such
an article grows faster than the article, and one with 167 claims did not fit the memory of
a CI runner (the audit of a small one needs 4 to 6 GB, more as the vocabulary grows). `tests/GapTypes` is therefore split by subject (`GapOrder`, `GapAlgebra`,
`GapPolynomials`, `GapGraphs`, `GapMatrices`); a new subject gets a new article (a folder
with `article.tex`, `check.args`, `Compiled.lean`, `Article.lean`, `Proofs.lean`,
`Certified.lean` after one of these, and a `[[lean_lib]]` in `lakefile.toml`).

An item is **done** when all of these hold, and the gate checks them:

1. the object has a phrase in the vocabulary and its Lean name is Mathlib's (or a wrapper
   `abbrev` of it in `<Field>Model.lean` that unfolds to Mathlib's name: the translator's output
   is then Mathlib's statement);
2. `tests/ModelsCheck/Check.lean` builds (the Lean meaning of the entry is the statement that
   the glossary says it is);
3. a sentence of a test article (`tests/Gap*/article.tex`) uses the phrase, is read without a
   finding, and the claim has a proof from Mathlib's lemmas or instances (`Proofs.lean`);
4. no other article reads differently (`ci.sh checks`: the same number of readings unchanged).

Rules for the agent:

- Take the rows in the order of `next` (classes first: a row with `classes_missing` is not
  offered). Add a batch of up to ten of one shape, then run the gate once: a vocabulary change
  rebuilds in 20–30 s, so a failing batch is bisected by `try`, not by the whole gate.
- The phrase is the name in `phrase` or the usual English name: first the way a mathematician
  would write the object in a lemma (`a path-connected set`, `the connected component of $x$`),
  as `Let $X$ be a ...` in `try`. If the sentence is not read, change the entry (the other
  kind of phrase, a hyphen), do not change the core.
- A **new noun or adjective may change how other articles read** (rule 12 of AGENTS.md; the
  `boolean ring` noun made `boolean` mean something else in `tests/TypeDefs`). If `gate` stage 5
  shows a DIFF in another article: remove the word, keep the class, record `skip` with the note.
- The status when it does not work: `stuck` with the reason in `note` (what `try` said), `skip`
  for an object that is technical or already read in other words (`note` names the words).
  Never leave a row `open` after trying it, and never record `done` before the gate has passed.
- Do not touch `Leanify/Translate*.lean`, `Leanify/Denote.lean` or `Leanify/Library/Fields.lean`
  for a ledger row: a row that needs them is `stuck` with `core:` and the need in `note`; those
  notes decide the work on the core (step 4 of the plan: the blocked groups of
  [docs/mathlib-gap.md](../docs/mathlib-gap.md) and the `core:` notes).

Known limits met by the first batch: `For every nonnegative integer $n$, the $n$th ... is
positive` is not read (name the term first: `We write $c_n$ for the $n$th central binomial
coefficient`); `$T_4$ space` is not read, `$T_4$-space` is; a noun that a field has in two
readings (the clash above) needs the other field's reading to be kept.

A modifier of a map with a set after it works in the noun phrase (`a map injective on $A$`) and
as a predicate (`$f$ is injective on $A$`, `surjective from $A$ onto $B$`): write it as a record
with `prenominal := false` and the sets as lambda binders (see `injective on $v$` in `Types.lean`).
There are no verbs: `$f$ maps $A$ into $B$`, `$a$ commutes with $b$` are not read, and a
participle with two objects (`mapping $A$ into $B$`) is not either; mark such rows `stuck`.
