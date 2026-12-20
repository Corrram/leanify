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

## Second queue and statement evidence

[The second queue](../docs/mathlib-queue.md) compares exact declaration names.
It includes skipped, previously reviewed and technical declarations. It also
checks public data constructors, separately from their parent types. It leaves
the first ledger's decisions intact. The extractor reads the Mathlib revision
pinned by this project.

After the inventory above and a build of the test articles, run

    python -B scripts/mathlib_evidence/scan.py --include-examples --results-only
    python -B scripts/mathlib_evidence/verify.py
    python scripts/mathlib_queue.py --evidence .mathlib-gap/evidence/statement-frontier.tsv

The last command calls `lake exe mathlibgap constructors`. Add `--reuse` to
reuse the constructor inventory at the same revision. The statement frontier
includes constructors even though the original inventory omits them. The
[scanner](../scripts/mathlib_evidence/README.md) records the source pin and
claim number for each example, and explains each skipped article in
`.mathlib-gap/evidence/articles.tsv`.

[Pending certificates](pending-certificates.tsv) is empty. The 5,680 articles
previously listed there now have certificates for all 10,309 claims. Lean
checked companion proofs for those claims. The statement evidence reader
checked the compiled source pins and the types of the verified theorems.
The [batch instructions](../scripts/mathlib_evidence/README.md) describe
how to repeat the checks. The header stays in place for future pending rows.

* `constructors.tsv` lists all data constructors, even those with verified examples.
* `constructor-reviews.tsv` records why an implementation detail needs no separate
  reading. Each note names a constructor and its Mathlib module. The queue checks
  both against the current inventory and copies the reason to the checklist.
  A review never supplies a model reference or a verified example. The constructor
  stays in the queue until an actual model reference appears.
* `constructions.tsv` lists names without a traced model reference.
* `witnesses.tsv` gives one verified statement per witnessed declaration.
* `unwitnessed.tsv` covers the rest, including any model names still needing examples.

These lists overlap. A declaration can appear inside a verified statement
through a coercion, a type class or a definition. A missing name can stand for
a construction expressed equivalently in another way. Use the rows to pick
examples and check the printed readings before judging mathematical support.

The extractor keeps the original signature and status of each unmarked
technical declaration in the raw inventory and `.mathlib-gap/technical.tsv`.
The table records its name, unfiltered status, reason and module. The summary
gives both counts so the size of the queue can be compared across inventories.

- `generated` covers the inductive helpers `ctorIdx`, `noConfusionType`,
  `ctorElimType` and `brecOn.go`. The extractor checks the parent inductive
  type, module and Lean's metadata for the corresponding generated declaration.
- `metaprogram` covers signatures using Lean expressions, Lean's metaprogramming
  monad or Mathlib tactic types, including records that store such values and
  operations whose signatures mention those records. It also includes rules
  registered in Lean's unification hint extension. Their types look like
  predicates, but their bodies tell the elaborator which expressions to
  unify. For example, `AlgebraicGeometry.Scheme.forget_obj_eq_coe` tells Lean
  to identify the forgetful functor on a scheme with the coercion to a type.
- `unsafe` means Lean marks the declaration unsafe. It cannot be used in a
  kernel-checked definition. For example, a lazy list can be observed as a
  sequence, but the reverse conversion `Stream'.Seq.toMLList` is unsafe.

These declarations earn no coverage. Previously marked rows and notes stay in
the ledger. Reusing an older inventory without this metadata leaves the rows
in their original queues. Run a fresh extraction to classify them.

When following a vocabulary structure, the extractor also reads its constructor
signature. This is where Lean stores the types of its fields. For example,
the carrier of a point in a localized module appears there. The traversal
stops at Mathlib declarations as before.

Run `lake build mathlibgap` followed by `lake env lean mathlib-gap/Inventory.lean`
to check the metadata filters and the coercion examples.

The inventory records where a function takes a proof as an argument. For example,
`Finset.pi` takes a family indexed by a point and a proof of membership. The two
arguments can be bundled as a point of the corresponding subtype. A transition
map in `Module.DirectLimit.of` uses the same construction on pairs with `i ≤ j`.
See `tests/GapRestrictedSectionData` and `tests/ModelsCheck/Devices.lean`.

The `guards` field records a relation only when all its recorded occurrences
are proof arguments of nested functions. The ledger uses this rule for equality,
inequality, strict and weak order, and membership. An equality returned by
`Iff.eq` remains a result to account for. Older raw inventories lack this field,
so run the command without `--reuse` once to collect it. A row can become
`open` through this rule. Only the vocabulary's Lean meanings count as coverage.

A conversion can hide a projection. For instance, applying a circle lift as
a function in `Leanify.Types.QTIsLiftOf` uses `CircleDeg1Lift.toOrderHom`.
The inventory follows a `DFunLike.coe` or `SetLike.coe` applied to a value
in a vocabulary definition. It reads the non-class projections in the
conversion function of that particular Mathlib instance and records the
instance in `via`. Naming the instance alone does not count. The proof of
injectivity contributes no projections. This measures the implementation
of a reading. A projection reached this way need not have its own phrase.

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
`Leanify/Library/TypesTableFirst.lean` (classes 134–153, constants 129–143) and `Hyperbolic.lean`,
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
with `prenominal := false` and the sets as lambda binders (see `injective on $v$` in `TypesModifiers.lean`).
There are no verbs: `$f$ maps $A$ into $B$`, `$a$ commutes with $b$` are not read, and a
participle with two objects (`mapping $A$ into $B$`) is not either; mark such rows `stuck`.

## Working in parallel

Several workers (people or agents) can add rows at the same time. Each has

- The vocabulary is split to limit compiler memory and keep each compiled
  module below the Windows file size limit. In `Leanify/Library`,
  `TypesTableFirst.lean` contains the earlier segments and the classes of
  `SegA`. Its constant tables continue in `TypesTableEarly.lean` (1–109),
  `TypesTableMiddle.lean` (110–209) and `TypesTable.lean` (210 onward).
  `TypesNouns.lean`, `TypesModifiers.lean` and `TypesNotions.lean`
  supply the three lists. `Types.lean` assembles them in order. The numeric
  indices continue across module boundaries. Later batches append entries to
  the lists in `Types.lean`. Check the assembled lists when looking for an
  existing phrase or choosing the next index.
  `TypesConstructions.lean` imports `TypesModel.lean` and supplies further
  Mathlib meanings for the second queue. Articles that use these meanings
  import the extra module in `Article.lean`. Both modules are listed in
  the field so that the generated model checks cover them together.
- a **segment** of the vocabulary: `SegA` … `SegE` in `Leanify/Library/TypesTableFirst.lean`, with the same
  lists as the vocabulary (`classes`, `table`, `kinds`, `kindMods`, `nouns`, `mods`, `notions`,
  `methods`), its lines under `«SegX: imports»` and `«SegX: meanings»` in
  `Leanify/Library/TypesModel.lean`, and its lines under `«SegX: test articles»` in `lakefile.toml`;
- a **slice** of the ledger (by the `module` column), so that no two workers try the same row;
- a **working copy** of its own (a git worktree on a branch of its own, with a build directory of
  its own), so that no two builds write the same files.

A worker writes only its segment, its marked lines and its own test articles (`tests/<Name>/`).
It does not write the lists above the segments, the core (`Leanify/*.lean`), `docs/`, the ledger
or another segment: two workers that change the same lines cannot be put together without
reading both. What it needs there (a class above that should give its new class, a form the
reader lacks) goes into its report.

- **Numbers.** In a segment, `K0 + i` is its `i`-th class and `C0 + j` its `j`-th constant, from
  `0`: `cls (K0 + 2)`, `gives := [K0 + 1, 33]`, `kind … [10, K0 + 3]`, `k1 (C0 + 5)`,
  `.constAt (C0 + 5) [P]`. The numbers of the lists above are written as they are (`cls 13`). A
  number of a segment written as a numeral is wrong as soon as the segment before it grows.
- **No class twice.** Before adding a class, `grep 'lean := w!"Name"' Leanify/Library/TypesTableFirst.lean`:
  a second class with the same Lean name is not found where the first is given.
- **One heavy command at a time.** The machine that the workers share has few cores and little
  memory: `lake build …`, `mathlib_item.py gate …` and `ci.sh …` run under
  `flock /tmp/leanify-build.lock`. `mathlib_item.py try` needs no lock.
- **The gate, in the working copy**, before the commit, for each new article:
  `flock /tmp/leanify-build.lock python3 scripts/mathlib_item.py gate tests/<Name>/article.tex --accept`.
  It rewrites `docs/glossary.md` and `tests/ModelsCheck/Check.lean`; these two are **not
  committed** (`git checkout -- docs/glossary.md tests/ModelsCheck/Check.lean` before `git add`):
  whoever puts the segments together writes them again for the whole vocabulary.
  With two new articles in one round, the last stage of the first gate fails as long as the
  second article has no `check.txt`: run the gate of each, and trust the last one.
- **The report**, `PAR_REPORT.md` at the root of the working copy (not committed): the rows done
  (`name<TAB>note`, one a line), the rows tried and not added (`name<TAB>stuck|skip<TAB>why`), a
  row for the table of `docs/writing.md` (the phrases, and what they mean), and what is needed
  outside the segment.

What a worker needed outside its segment is collected in [backlog.md](backlog.md).

Putting the segments together: the commits of the branches are picked onto the main branch in the
order of the segments (they touch different lines), the pins of the new articles are written
again (the numbers of a later segment move by the entries of the earlier ones: `leanify prepare`),
the gate runs for every new article, and the rows of the reports are marked in the ledger.


After a round the segments are **closed**: each keeps its entries under a name of its own
(`SegA1` … `SegD1` for the first round) with its first numbers as numerals, so that the numbers
of its entries are fixed and an entry above may name them, and empty segments `SegA` … `SegE`
are opened after them for the next round. A worker of a later round reads the closed segments
as it reads the lists above (it does not write them), and looks there too before it adds a
class or a phrase: an adjective that two structures have, of which one gives the other, must
be listed with the more special structure first (`finitely presented` of an algebra before
that of a module), and two segments cannot order their entries between them: such a phrase is
reported, not added twice.
