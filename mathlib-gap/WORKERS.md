# Adding ledger rows in parallel: the worker's guide

This is the guide for one worker of a round of parallel work on the ledger
([README.md](README.md), *Working in parallel*). A worker has a working copy, a segment of the
vocabulary of types (or, for the worker on numbers, the fields of numbers) and a slice of the
ledger. It turns rows of its slice into entries of the vocabulary, each with a claim in a small
test article whose proof is Mathlib's, and it reports which rows it did.

Read this guide once, then [README.md](README.md) (the ledger's columns), then the parts of
`Leanify/Library/Types.lean` named below. The closed segments of earlier rounds (`SegA1` …
`SegE2`) are the best examples: they are written exactly the way your segment is.

## Your setup

- Your working copy is a git worktree on a branch of its own (`par-X`). Begin every shell
  command with `cd <your copy> && export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH`.
- The `.git` directory is shared with the other workers: no `git stash`, `git worktree`,
  `git gc`, no switching branches. Commit on your branch only. Never write outside your copy.
- The machine has two cores and seven GB of memory for all workers. **Heavy commands** (every
  `lake build …`, `mathlib_item.py gate …`, `ci.sh …`, and `lake env lean FILE` on a file that
  imports Mathlib) run as `flock /tmp/leanify-build.lock <command>`, with a shell timeout of
  600000 ms; if a command times out while waiting for the lock, run it again. Light commands
  (`mathlib_item.py try`, `.lake/build/bin/leanify check`, `mathlib_item.py article …`, `grep`)
  need no lock.
- Build seldom: gather many entries, build once, then try all their sentences.

## What you may write

- `Leanify/Library/Types.lean`: only the lists inside your open segment `namespace SegX`
  (replace `:= []` by your entries; the comments `«SegX: …»` name each list).
- `Leanify/Library/TypesModel/Base.lean`: your imports after `-- «SegX: imports»` (before the
  comment that closes the imports of the segment), and your Lean meanings after
  `-- «SegX: meanings»`, after what earlier rounds wrote there, before `-- (end of segment X)`.
- `lakefile.toml`: your libraries in the region `# «SegX: test articles»` (the helper below
  writes them).
- your own new folders `tests/<Name>/`, with the names you were given.

Do **not** write: the lists above the segments, the closed segments, any other file of
`Leanify/` (the core), `docs/`, `mathlib-gap/ledger.tsv`, `backlog.md`, other segments. Two
workers who change the same lines cannot be put together. What you need there goes into your
report (section 5).

## Numbers in a segment

A class or a constant is named by its place in the whole list, which depends on the segments
before yours. Inside your segment, write your own numbers from the segment's first one:
`K0 + i` is your `i`-th class (from 0), `C0 + j` your `j`-th constant. So: `cls (K0 + 2)`,
`clsOver (K0 + 2) Q`, `gives := [K0 + 1, 33]`, `kind … [10, K0 + 3] …`, `kindAdj … (K0 + 4) …`,
`k1 (C0 + 5)`, `kk1 (C0 + 6)`, `.constAt (C0 + 5) [P]`, `const := C0 + 7`. Classes and constants
of the lists above and of closed segments keep their numerals or their closed names
(`cls 13`, `SegB1.K0 + 50`). Never write one of your own numbers as a numeral. Keep a comment
`-- K0 + i` / `-- C0 + j` at the end of each class and constant line.

## The pieces of an entry

Types (`Types.lean`, top): `P` is the type that a sentence binds (`par 0`), `Q` a second one
(`par 1`), `SP` a subset of `P` (`P ⟶ .prop`), `PQ` a map from `P` to `Q`, `SQ`, `RP` a relation,
`.real` a number. `cls c` is the class `c` at `P`, `cls c Q` at `Q`, `clsOver c Q` a class of `P`
over `Q` (`Module Q P`). Built types: `POL` (polynomials over `P`), `GR` (simple graphs on `P`),
`MAT` (square matrices over `P` indexed by `Q`).

- **A class** (`classes`): `{ name := w!"floor ring", lean := w!"FloorRing", needs := [10, 34] }`.
  `needs`: the classes it is stated with; `gives`: the classes it gives (a ring gives a monoid);
  `prop := true` for a class whose values are propositions (`IsGalois`, `T2Space`);
  `args := [.par 1], argNeeds := [11]` for a class over a second type (`Algebra Q P`, see
  `bialgebra`); `carried := [.mul]`/`[.add]`/`[.le]` for a class that carries the notation.
  **A class must be a class of Lean**: Mathlib's predicates of a type that are `def`s
  (`IsMulTorsion`, `Monoid.ExponentExists`) get a class of their own in `TypesModel/Base.lean`
  (`class IsMulTorsionType (α : Type) [Monoid α] : Prop where out : IsMulTorsion α`, see that one)
  and the entry names it. A class with a universe parameter for other types (`HasRankNullity`)
  is fixed the same way (`HasRankNullityType`). `grep 'lean := w!"Name"' Leanify/Library/Types.lean`
  before adding a class: a class may be there once only.
- **A constant** (`table`): `(type, TeX name, Lean name, classes it needs)`, e.g.
  `(P ⟶ P ⟶ .prop, w!"#1\\lessdot #2", w!"Leanify.Types.CovByOf", [cls 31])`,
  `(PQ ⟶ .prop, w!"\\operatorname{DenseRange}", w!"Leanify.Types.HasDenseRange", [cls 13 Q])`,
  `(.real ⟶ SP ⟶ SP, w!"\\operatorname{thickening}", w!"Leanify.Types.thickeningOf", [cls 196])`.
  The Lean name is a wrapper in `TypesModel/Base.lean`, an `abbrev` with the classes as instance
  arguments in the order of the list, sets as `α → Prop` (`Set α`), numbers as `ℝ`:
  `abbrev CovByOf [LT α] (a b : α) : Prop := a ⋖ b`,
  `noncomputable abbrev floorOf [Ring α] [LinearOrder α] [FloorRing α] (x : α) : ℝ := ((⌊x⌋ : ℤ) : ℝ)`;
  a natural number argument is `(n : ℝ)` used as `⌊n⌋₊`. A wrapper of a second type names it:
  `abbrev IsConjRootOver {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (x y : α)`.
  Give wrappers names that say what they are (`RingKrullDimLEOf`, not `KrullDimLEOf`), and
  `grep` that the name is new. Add the Mathlib module to your imports.
- **Phrases**, with the builders above the lists (read their doc comments):
  - nouns of types: `kind phrase!"floor ring" phrase!"floor rings" [10, 34, 107, 225] "doc"`;
    over another type: `kindOver phrase!"coalgebra" phrase!"coalgebras" [cls 24, clsOver 35 Q, clsOver 235 Q] "doc"`;
  - their adjectives: `kindAdj phrase!"preregular" 232 "doc"`; after the noun: the record form
    `{ phrase := phrase!"bounded below", prenominal := false, ty := .kind 0, pred := .lam (.kind 0) .tt (.inst (cls 193)), doc := "…" }`;
    with a number: `kindNum phrase!"with chains of length at most $v$" (.app (.constAt (C0 + 0) [P]) (.loc 1)) "doc"`;
  - of elements: `elemAdj phrase!"regular" (k1 279) "doc"`, `elemNoun phrase!"atom" phrase!"atoms" (k1 273) "doc"`;
    a relation of two elements after the noun: the record of `covered by $v$`;
  - of subsets: `preS phrase!"semilinear" (k1 (C0 + 23)) "doc"`, `subsetNoun phrase!"antichain" phrase!"antichains" (k1 284) "doc"`;
  - of maps: `mapAdj phrase!"uniformly inducing" (kk1 286) "doc"`, `mapNoun phrase!"uniform embedding" phrase!"uniform embeddings" (kk1 287) "doc"`,
    after the noun: `{ phrase := phrase!"with dense range", prenominal := false, ty := PQ, pred := mapP (kk1 285), doc := "…" }`;
  - notions (`the … of $v$`): `{ name := phrase!"floor of $v$", ty := P ⟶ .real, value := .constAt 268 [P], doc := "…" }`;
    of a type: `{ name := phrase!"unit rank of $v$", ty := SP ⟶ .real, value := close <| lamT SP (fun _ => tt) fun _ => k (C0 + 6), doc := "…" }`.
  Words in `phrase!` are lower case (`phrase!"coxeter group"`). Every entry has a `doc` that ends
  with the Mathlib name: `(Mathlib \`FloorRing\`)` — the report and the glossary use it.

## What the reader reads, and what not

Read: `Let $X$ be a NOUN` (and `an ADJ NOUN`, `a NOUN $X$ over $K$`, `a NOUN of … with …`),
`let $a,b\in X$`, `let $A\subseteq X$ be ADJ`, `let $f\colon X\to Y$ be a NOUN`, `Then $X$ is ADJ`,
`Then $a$ is a NOUN of $X$`, `If $a$ is ADJ, then …`, formulas with the notations of the types,
`the NOTION of $a$ equals …`, `… is at most …`, `… is positive`, `… is nonnegative`.

Not read (write the sentence another way, or record the row as `stuck`): verbs (`$f$ maps $A$
into $B$`, `$a$ commutes with $b$`, `$R$ has the rank condition`), a numeral as the subject
(`Then $1$ is …`), `$A$ is a subset of $B$` between two notions, `Let $A,B$ be …` with two letters
and a noun over another type, a noun over another type said of a type (`Then $M$ is a module
over $R$`). Not objects of the reader at all: `Finset`, `Fin n`, `Multiset`, `List`, families
indexed by a type, sets of sets, filters, measures, categories, manifolds, bundles, derivatives
between normed spaces, permutations as objects, types that depend on a number. Such rows are
`stuck` with `core: …` in the reason.

## Pitfalls met by earlier workers

- **Same words, two meanings.** Before adding a phrase, `grep -n 'phrase!"WORDS' Leanify/Library/Types.lean`.
  Two adjectives of types with the same words are told apart by the structure of the noun only
  for prenominal adjectives; of two *postnominal* modifiers of types with the same words, the
  first in the list is read whatever the noun (`of Krull dimension at most $n$` of ordered sets
  hid the one of rings). An adjective that two structures have, of which one gives the other
  (`finitely presented` of modules and of algebras), must list the more special one first — two
  segments cannot do that: use other words, or report it.
- `Every KIND is ADJ` reads an adjective of subsets before one of types: a word that is an
  adjective of spaces is a noun of subsets (`a discrete subset`), not an adjective.
- A hyphen: `non-unital` is read as one word `nonunital` (write the phrase so); a hyphenated word
  works in nouns and adjectives (`well-founded`) but not inside a `kindNum` phrase.
- An article's own definition and a modifier of the vocabulary with the same words clash
  (`conjugate to` in `tests/TypeMaps`): the gate's stage 5 shows it; drop the modifier.
- Classes: `prop := true` for propositions; a `def` is no class (above); universes fixed.
- A constant may need a property class (`[cls 11, cls 48]`: `CommRing`, `IsDomain`). Its
  entries are read at every type with the structures, and the claim asks that a binder in
  force (`Let $R$ be an integral domain`) or a hypothesis (`If $R$ is an integral domain,
  then …`) state the property; otherwise the sentence is a finding that names the property
  and the type. No classical `if` in the wrapper is needed for it. A definition of an article
  cannot use such a constant (a definition is made for the structures of its types).
- Claims must be **true**: `IsFreeAddGroup` is not commutative, `Subgroup.IsComplement` of two
  subsets is not symmetric. Read the Mathlib statement you prove.
- A claim with a power `x^n` asks that `n` is a natural number: its `meaningfulK` is not `True`,
  prove it (see `isNat_of` in `tests/GapPolynomialRings/Proofs.lean`). A number hypothesis
  `n` integer is `Leanify.Prelude.isInt n`.

## A test article

    python3 scripts/mathlib_item.py article new GapName --region SegX --template GapRelations \
        --title "What the article is about" --desc "what the entries are, in a sentence."
    python3 scripts/mathlib_item.py article add GapName label 'Let $X$ be … . Then … .' 'intro X _ a; exact …'
    python3 scripts/mathlib_item.py article refresh GapName      # pin, check.txt, what is not read
    flock /tmp/leanify-build.lock lake build GapName.Certified   # the kernel checks the proofs

`add` appends a lemma and `proofK` (K counts the lemmas, from 0; a lemma must give exactly one
claim). To change a sentence or a proof, edit `article.tex` / `Proofs.lean` directly, then
`refresh`. `refresh` prints what is not read and whether lemmas, claims and proofs match.
Use `python3 scripts/mathlib_item.py try types 'SENTENCE'` (no lock) to try sentences first:
it prints the claim as the reader reads it, or why it is not read.

Proofs: `theorem proofK : obligationK := ⟨True.intro, by unfold claimK; intro …; exact …⟩`.
Look at the claim in `check.txt` to see the binders (`intro X _ a` for a type, its class, an
element). The wrappers are `abbrev`s, so Mathlib's lemmas apply (`exact h.symm`, `exact
Set.finite_Icc a b`); `show` states the unfolded goal; `classical` for decidability; `convert`
when instances differ; `exact_mod_cast` for casts to `ℝ`; `simp only [wrapper, h, ↓reduceDIte]`
for a wrapper with `if`. Warnings of linters are errors (unused simp arguments, unused tactics,
deprecated lemmas: take the new name). Find lemmas with
`grep -rn "theorem NAME\|lemma NAME" .lake/packages/mathlib/Mathlib`. A claim that only binds
the type (`Then $a\cdot 1=a$`) checks the phrase and the class; prefer a real property when
Mathlib has one.

At most about 40 lemmas in an article; begin a second article rather than a long one.

## The round

1. Read your slice (`PAR_SLICE.tsv`: rank, shape, name, uses, phrase, classes, classes_missing,
   sig, doc, module). Look at the Mathlib declaration of each row you take
   (`grep -rn "def NAME\|class NAME\|structure NAME" .lake/packages/mathlib/Mathlib`).
2. Add entries for 15–30 rows at a time: classes, constants, wrappers, imports, phrases.
3. `flock /tmp/leanify-build.lock lake build leanify glossary Leanify.Library.TypesModel`.
4. Try the sentences, write the article and the proofs, `refresh`, build the certificate.
5. Commit: `git checkout -- docs/glossary.md tests/ModelsCheck/Check.lean` (generated files are
   not committed), `git add -A`, `git commit` with a message `Mathlib vocabulary (segment X,
   round N): what` and the attribution lines you were given. Then update `PAR_REPORT.md`.
6. Repeat while there is time. At the end, run the gate **once**, on your last article, with
   all your articles in place:
   `flock /tmp/leanify-build.lock python3 scripts/mathlib_item.py gate tests/GapLast/article.tex --accept`.
   It must show `3 models … ok` (every class and constant has its Mathlib meaning) and
   `420 of 420 readings unchanged`. If not: fix (a word that changes another article's reading
   goes; a class that is no Lean class gets a class of its own), run it again, commit.

## The report

`PAR_REPORT.md` at the root of your copy (it is not committed). Write it after your first
commit and update it after every commit, so that it is right even if you stop early:

    ## 1. Commits and articles
    (hashes; articles and their claim counts; whether the final gate passed)
    ## 2. ROWS DONE
    Name<TAB>note                 (one row a line: the exact ledger name, a real TAB; a row is
                                   done when a claim of a test article uses its entry)
    ## 3. ROWS NOT ADDED
    Name<TAB>stuck|skip<TAB>why    (`stuck`: tried, the reason; `core: …` when the reader lacks
                                   something; `skip`: technical, or read already in other words;
                                   write "not tried" in the reason of a row that should stay open)
    ## 4. DOCS
    | `phrase`, `phrase`, … | **what they are**: the Mathlib names … |   (one table row)
    ## 5. NEEDED OUTSIDE THE SEGMENT
    (classes above that should give one of yours, forms the reader lacks, clashes you avoided)

## The worker on numbers

One worker of a round may have the **fields of numbers** instead of a segment of types: the
functions and predicates of real, complex, natural and integer numbers (Mathlib's
`NumberTheory`, `Data.Nat`, `Data.Int`, `Analysis.SpecialFunctions`, functions of `ℝ` and `ℂ`).
They are not `types`: each is a constant of a field that `\usepackage{leanify}` loads.

- **What it may write**: the fields of the groups `numbertheory`, `elementary` and the fields
  `complex`, `combinatorics`, `counting` (their files `Leanify/Library/<Field>.lean` and
  `<Field>Model.lean`; `Leanify/Library/Fields.lean` lists the groups), the imports of
  `tests/Default/Article.lean` and `tests/Fields/Article.lean`, its own test articles (region
  `# «Numbers: test articles»` of `lakefile.toml`, template `tests/GapNumbers`). No other worker
  writes these files. It does not write `Types.lean`, `TypesModel/Base.lean` or `Fields.lean`.
- **How a field is written**: read the field's file. Its constants are lists by position
  (`consts`, `constNames`, `constLean`, `modules`): append at the end of each list, never in the
  middle (the indices of the symbols and notions are positions). A function of natural numbers
  is a function of real numbers that takes the integer part of its argument, with a domain
  (`posIntDom`), and its Lean meaning is a definition in `<Field>Model.lean` (see
  `Leanify.Arithmetic.totient`); a Mathlib function of `ℝ` is named directly
  (`Hyperbolic.lean`: `Real.arsinh`). Notions are made with the field's builders (`of1`, `of2`),
  symbols with their domains (`doms`). `git show b52f78b` and `git show 657efbb` are two earlier
  batches of this kind.
- **Imports**: a Mathlib module that a field's meaning needs is imported in its `…Model.lean`;
  where a field names a Mathlib declaration directly, the module goes into the imports of
  `tests/Default/Article.lean` and `tests/Fields/Article.lean` too (CI builds them: without the
  import, "the Lean meaning … is not there"), and into your article's `Article.lean`.
- **Readings**: these fields are read in every article that loads the default vocabulary, so a
  new word or symbol can change how another article is read: the gate's stage 5 (`420 of 420
  readings unchanged`) and stage 2 (no phrase with several meanings) say so. A symbol that is
  common in other senses (a single letter, `\psi`) is no good name.
- **Test articles**: `article new GapName --region Numbers --template GapNumbers …`; the fields
  that the article loads are listed in three places, which must agree: `\usepackage[vocab={…}]`
  in `article.tex`, `check.args`, and `Leanify.Fields.select [...]` in `Compiled.lean`.
  Sentences are about numbers: `For every positive integer $n$, …`, `We have …`.
- **Builds**: `flock /tmp/leanify-build.lock lake build leanify glossary`, the model files you
  changed (`Leanify.Library.ArithmeticModel` …), your certificates, and once before the gate
  `flock /tmp/leanify-build.lock lake build Default.Article Fields.Article` (long).
