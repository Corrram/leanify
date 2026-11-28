# Types with structure in the core: a design

A random sample of 25 articles ([Closing the gap to Mathlib](mathlib-coverage.md)) is
read to less than 1%, and the first reason is the same in most of them: the first
sentence of a result binds a type with structure (`Let $H$ be a complex Hilbert space`,
`Let $R$ be a graded commutative ring and $M$ a graded $R$-module`), and the core language
has none. This page proposes how to give it one, and what that costs. Nothing of it is
built; it is written to be decided on.

## Where the core stands

* **Types** (`Leanify/Syntax.lean`): `real`, `prop`, `fn a b`, `base k`. A base type is
  one fixed Lean type per vocabulary (`Mat`, `Vec`, `RVec`).
* **Structures today** (`Leanify/Library/Structures.lean`, 1033 lines, with 1204 lines of
  Mathlib side): because the language is simply typed, the elements of all groups, rings
  and spaces have one type `El`, an element carries the operations of its structure, and a
  structure is a set of elements. `Let $G$ be a group` asks that Mathlib's `Group` exists on
  the points of that set. It works, and `for every group` means every group of at most
  `2^𝔠` elements.
* **Why this does not extend.** Every kind of structure is written by hand into that one
  type: its operations into the record that elements carry, its noun as a predicate that
  ties them to a Mathlib class. A structure with further data (an inner product, a grading,
  a measure, a differential form) changes the record for all. The sample asks for dozens
  of kinds; the encoding is a closed world.
* **Notation by exact type.** A method is found by `m.ty == t` (`Elab.method`): `x+y` has a
  meaning on the type `Vec`, not on "any type with an addition".
* **Meaning by a function.** `Denote.denote : Tm → Val` (389 lines) gives every term its
  Lean value, and `#leanify_semantics` states each claim as that value, by `rfl`.

## The proposal in one paragraph

Let a sentence bind a **type**, with the Mathlib classes that its noun names, as it binds a
number today; let constants and notation be **polymorphic** over such types; and give the
terms that use this their Lean meaning by **translating** them to Lean terms, where Lean
itself finds the instances, instead of by the function `denote`. Everything that is read
today keeps its core, its `denote` and its `rfl` certificate.

`Let $G$ be a group and let $g,h\in G$. Then $(gh)^{-1}=h^{-1}g^{-1}$.` is then stated as

```lean
∀ (G : Type) [Group G] (g h : G), (g * h)⁻¹ = h⁻¹ * g⁻¹
```

which is the statement a reader of Mathlib expects, for every group.

## The core language

```lean
inductive Ty where
  | real | prop | fn (a b : Ty) | base (k : Nat)      -- as now
  | tvar (i : Nat)                 -- a type that the sentence binds: `G`
  | tapp (c : Nat) (args : List Ty) -- a type that the vocabulary builds: `Subgroup G`, `G →* H`

/-- `Group G`, `Module R M`, `TopologicalSpace X`: a class of the vocabulary at types. -/
structure Constraint where
  cls : Nat
  args : List Ty
```

* **Binders of types.** `Tm` gets `allTy (cs : List Constraint) (body : Tm)` and `exTy`: for
  every type with these classes. A noun of a structure (`group`, `locally compact Hausdorff
  space`, `module over $R$`) is a list of constraints; an adjective of a structure adds one
  (`compact` is `CompactSpace X`) or is a proposition about it (`simple` is
  `IsSimpleGroup G`).
* **Polymorphic constants.** A constant of the vocabulary has a scheme: type parameters,
  constraints, a type (`mul : ∀ α [Mul α], α → α → α`). Its use names the types
  (`constAt i tys`); the instances are not written in the term.
* **Notation by class.** A method is keyed by a class, not by a type: `xy` is `mul` on any
  type whose constraints give `Mul`. The methods of the fixed types (`Vec`, `Mat`) stay as
  they are.
* **What a type may depend on.** Types only, in the first version: `Subgroup G`,
  `G →* H`, `Module R M`. A type that depends on a number (`Fin n → ℝ`, `ZMod n`,
  `Matrix (Fin m) (Fin n) ℝ`) keeps today's encoding, with the size as a datum; allowing
  numbers of the core as arguments of `tapp` is a later step.
* **Subobjects** are elements of a type built for them (`H : Subgroup G`), with membership
  as their method, as Mathlib has them; a plain subset stays a predicate.

## The vocabulary

Three new tables, each entry a name and a Lean name:

| Table | Entry | Lean |
| --- | --- | --- |
| classes | `group` | `Group` |
| | `module over $v$` | `Module` (with the classes it presupposes) |
| | `Hilbert space` over `ℂ` | `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace` |
| type constructors | `subgroup of $v$` | `Subgroup` |
| | `homomorphism` from `G` to `H` | `MonoidHom` |
| class hierarchy | `Group` gives `Monoid` gives `Mul` | `inferInstance` |

A noun costs a line, not a page: this is where the 2237 lines of `structures` go, and why
the sample's nouns (`locally compact space`, `graded commutative ring`, `complex Banach
space`) become cheap. The tables can be drafted from Mathlib's class declarations and
checked like every other Lean name of the vocabulary (`tests/ModelsCheck`): each class at
its arity, each line of the hierarchy as `example [Group α] : Monoid α := inferInstance`.

## Checking while writing stays without Mathlib

`leanify check` reads an article in seconds with no Mathlib, and must keep doing so. Types
are given by the binders, so the checker needs no inference beyond matching the type
parameters of a constant against its arguments. Whether a class is there (`gh` of elements
of a topological space has no meaning) it decides from the hierarchy table, by closure:
no search in Mathlib.

Lean's own instance search is the authority when the article is certified. The two can
differ only where the table differs from Mathlib, which the check of the table excludes
for the entries it has; an instance that Mathlib finds and the table lacks is a sentence
that is not read, with a finding that names the class.

## Meaning and certificates

| | Today | With types that are bound |
| --- | --- | --- |
| Reading | `compileArticle vocab source = some doc`, checked by the kernel | the same: the compiler stays structural and fuel-bounded |
| Meaning of a claim | `denote M G claim`, a Lean function | for a claim without bound types: the same. For a claim with them: the Lean term that a translator builds from the compiled term (`Tm → MetaM Expr`), with instances found by Lean |
| Tie between them | `rfl` | without bound types: `rfl`, as now. With them: the translator is trusted, as the builder of the model is today |
| What a reader of the certificate reads | Lean definitions over `ℝ` and the fixed types | Mathlib's own statements |

The translator is `denote` written once more at the level of terms: about as long (some
400 lines), structural, and for the terms that both cover it can be checked against
`denote` by `rfl` on every claim of the test articles. An object-level `denote` for bound
types would have to carry every instance as an explicit argument and rebuild Mathlib's
class hierarchy inside the core; that is the alternative this design rejects.

Definedness does not change: a scheme has its domain as a method has today (`x/y` asks
`y ≠ 0` in a field), and the condition is translated with the claim.

## What it costs, by file

Estimates, not measurements.

| File | Lines today | Change |
| --- | ---: | --- |
| `Syntax.lean` | 468 | `Ty`, `Constraint`, the two binders, `constAt`; shifting and substitution over them. Small. |
| `Vocab.lean` | 843 | the three tables; `append` and `remap` over them. Small. |
| `Elab.lean` | 4373 | the large part. `method`, `callMethod`, `coerce`, `arith`, `relTm` look a type up by equality; each needs the lookup by class beside it. The scheme of a constant is instantiated at its use. Several hundred new lines, and most existing arms untouched because they match fixed types. |
| `Doc.lean` | 9910 | a binder is `⟨name, ty, pred⟩`; a bound type is a second kind of binder, and every place that wraps binders around a claim (`wrap`, `scopeOf`) must carry it. Mechanical and wide. |
| `Grammar.lean` | 9979 | none for the binders (`Let $G$ be a group` is a noun phrase already). |
| `Denote.lean`, `Semantics.lean` | 474 | none. |
| `Readable.lean`, `Certify.lean` | 809 | the translator, and a second way to state a claim. |
| `Tactic.lean` | 610 | the automatic proofs meet Mathlib's statements directly, without unfolding `denote`: likely simpler, to be seen. |
| `Library/Structures*.lean` | 2237 | rewritten as tables, some 300 lines; its test articles must read as before. |

## Order of work

0. **A Mathlib that the work can be built against.** Every Mathlib-side file of the last
   days was written without compiling it. This design is mostly Mathlib side; it cannot
   be done blind.
1. **One sentence, end to end**: the group sentence above, from the article to the Lean
   statement, beside today's reading of it. This decides the shape of `Ty`, of the binder
   and of the translator with the least code.
2. **The field `structures` on the new core**, its test articles unchanged in what they
   read. From here the old encoding is not needed.
3. **Nouns of the sample**, a line each: topological and metric notions, normed, Banach and
   Hilbert spaces, graded rings and modules, measurable spaces and measures on a type.
   Measured on the sample: the results whose first sentence is read.
4. **Types that depend on numbers**, and with them vectors, matrices and random vectors as
   Mathlib has them.

Steps 2.2 and 2.3 of the plan (the article's own nouns, tuples) come after step 1 here,
because an object of the article is very often a type with data (`a symplectic manifold
$(M,\omega)$`, `a frame $(W,R)$`).

## Risks

* **Two checkers.** The table and Lean can disagree; the check of the table bounds this,
  it does not remove it.
* **Messages.** When Lean refuses a translated term, the author must be told in the words
  of the article, not Lean's.
* **Universe.** `∀ (G : Type)` is every group whose elements form a small type. That is
  more than today, and less than `Type*`.
* **Mathlib moves.** Class names change; the generated check finds it at the next build.
* **Size.** Step 2 alone touches the two largest files. It is weeks of work, not days.

## What was considered and not proposed

* **More kinds in the one type of elements.** It is what exists; the sample shows it does
  not reach.
* **No core at all**: compile sentences straight to Lean syntax. It would lose the reading
  without Mathlib, the kernel-checked reading and the `rfl` certificates of everything read
  today.
