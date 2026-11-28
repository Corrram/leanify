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
number today; let constants and notation be **polymorphic** over such types; and extend
the function `denote` to them, so that every claim keeps the certificate it has today: its
Lean statement is its meaning, checked by the kernel.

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

The guarantee of a certificate does not change: **the Lean statement of every claim is the
meaning of its reading, and the kernel checks that.** No claim gets its statement from a
program that has to be trusted.

| | Today | With types that are bound |
| --- | --- | --- |
| Reading | `compileArticle vocab source = some doc`, checked by the kernel | the same: the compiler stays structural and fuel-bounded |
| Meaning of a claim | `denote M G claim`, a Lean function | the same function, extended: a bound type is a Lean type, and each of its classes an instance that is bound with it |
| Tie between them | `rfl` | `rfl` |
| What a reader of the certificate reads | Lean definitions over `ℝ` and the fixed types | Mathlib's own statements, each proved equal to the meaning by the kernel |

How `denote` reaches Mathlib's classes without a search:

* `allTy cs body` means `∀ (α : Type) (i₁ : C₁ α) …, body`: the instances are bound as the
  type is, and the model says which Lean class each class of the vocabulary is.
* A constant at a type needs an instance of its class (`mul` needs `Mul G` where `Group G`
  is bound). The compiler writes the path from the bound class to the needed one into the
  term, by the hierarchy table, and the model gives each line of the table its Lean
  function (`fun [Group α] => (inferInstance : Monoid α)`). `denote` applies them; it does
  not look anything up.
* The statement in Mathlib's words (`∀ (G : Type) [Group G] (g h : G), …`) is written by
  a program, as the readable statements are today, and is not trusted: the certificate
  has the theorem that it is the meaning, checked by the kernel.

What this costs beyond the translator that an earlier version of this page proposed:
`Denote.lean` (389 lines) grows by the types and instances that are bound, and a value
may now be a type or an instance. Two things have to be found out with the first sentence
(step 1 below), because they decide whether the tie is `rfl` or needs a short proof: that
the instance which the table's path builds is the one Mathlib's notation uses, by
definition, and that the kernel checks the tie in reasonable time.

Definedness does not change: a scheme has its domain as a method has today (`x/y` asks
`y ≠ 0` in a field), and the condition is part of the meaning.

## What it costs, by file

Estimates, not measurements.

| File | Lines today | Change |
| --- | ---: | --- |
| `Syntax.lean` | 468 | `Ty`, `Constraint`, the two binders, `constAt`; shifting and substitution over them. Small. |
| `Vocab.lean` | 843 | the three tables; `append` and `remap` over them. Small. |
| `Elab.lean` | 4373 | the large part. `method`, `callMethod`, `coerce`, `arith`, `relTm` look a type up by equality; each needs the lookup by class beside it. The scheme of a constant is instantiated at its use. Several hundred new lines, and most existing arms untouched because they match fixed types. |
| `Doc.lean` | 9910 | a binder is `⟨name, ty, pred⟩`; a bound type is a second kind of binder, and every place that wraps binders around a claim (`wrap`, `scopeOf`) must carry it. Mechanical and wide. |
| `Grammar.lean` | 9979 | none for the binders (`Let $G$ be a group` is a noun phrase already). |
| `Denote.lean`, `Semantics.lean` | 474 | bound types and their instances as values; the meaning of the two binders and of a constant at a type. The part that needs most care. |
| `Readable.lean`, `Certify.lean` | 809 | the readable statement of a claim with bound types, and its tie to the meaning. |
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
* **A trusted translator** for the claims with bound types: a program that writes their
  Lean statements, with Lean finding the instances and no kernel-checked tie to the
  reading. Cheaper, and rejected: a leanified article is guaranteed correct only if no
  step between its text and its theorems has to be believed.
* **No core at all**: compile sentences straight to Lean syntax. It would lose the reading
  without Mathlib, the kernel-checked reading and the `rfl` certificates of everything read
  today.
