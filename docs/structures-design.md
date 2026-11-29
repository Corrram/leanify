# Types with structure in the core

A random sample of 25 articles ([Closing the gap to Mathlib](mathlib-coverage.md)) is
read to less than 1%, and the first reason is the same in most of them: the first
sentence of a result binds a type with structure (`Let $H$ be a complex Hilbert space`,
`Let $R$ be a graded commutative ring and $M$ a graded $R$-module`). This page says how
the core language binds such a type, what is built of it, and what is next.

`Let $G$ be a group and let $g,h\in G$. Then $(gh)^{-1}=h^{-1}g^{-1}$.` is stated as

```lean
∀ (G : Type) [Group G] (g h : G), (g * h)⁻¹ = h⁻¹ * g⁻¹
```

which is the statement a reader of Mathlib expects, for every group. The field `types`
reads it so today, and `tests/Types` goes from the article to a certificate.

## Where the core stood

* **Types**: `real`, `prop`, `fn a b`, `base k`, a base type being one fixed Lean type of
  the vocabulary (`Mat`, `Vec`).
* **Structures** (the field `structures`): because every type is fixed, the elements of
  all groups, rings and spaces have one type `El`, an element carries the operations of
  its structure, and a structure is a set of elements. Every kind of structure is written
  by hand into that type; the sample asks for dozens of kinds. It is a closed world.
* **Notation by exact type**: `x+y` has a meaning on the type `Vec`, not on any type with
  an addition.

## What is built

### The core language (`Leanify/Syntax.lean`)

```lean
inductive Ty where
  | real | prop | fn (a b : Ty) | base (k : Nat)   -- as before
  | tvar (n : Nat)        -- the n-th type that the article binds: the elements of `G`
  | kind (n : Nat)        -- the type of the variable that is that type: `∀ G : kind n, …`
  | par (j : Nat)         -- a type parameter of an entry of the vocabulary
  | tcon (c : Nat) | tapp (f a : Ty)   -- a class at a type: `TopologicalSpace X`
```

and three constructions of terms: `constAt i tys` (a constant of the vocabulary at
types: the multiplication of `G`), `inst c` (a structure of the class `c` is there) and
`numAt n t` (the numeral `n` as an element of `t`).

* **A binder of a type is a binder.** `Let $G$ be a group` binds a variable `G` of the
  type `kind n`, with the hypothesis `inst (Group G)`, exactly as `Let $x$ be a positive
  number` binds `x` with `0 < x`. Everything that the compiler does with binders
  (standing assumptions, `for every`, `there is`, the binders a claim needs) is done with
  them unchanged.
* **Types have numbers, not positions.** `tvar n` is the `n`-th type that the article
  bound. A letter that is bound again with the same classes is the same type (every
  result may begin with `Let $G$ be a group`), so terms are moved between sentences
  without renumbering.
* **Properties are hypotheses, not another type.** `finite`, `compact`, `Hausdorff` are
  classes without data: a `finite group` is the type of a `group`, with one hypothesis
  more.
* **One structure of each kind.** Of two classes of a noun phrase of which one gives the
  other, the stronger is kept (`abelian group` is `CommGroup`, not `Group` and
  `CommGroup`, which would be two multiplications). Two classes that give the same class
  and are not such a pair are refused with a finding.
* **Every claim is closed over its types**, also where no formula names the type (`Then
  $gh=hg$.`), with the classes of the binder in force.

### The vocabulary (`Leanify/Vocab.lean`, `Leanify/Library/Types.lean`)

* **Classes** (`Vocab.tycons`): a name, the Lean class, the classes it gives (`Group`
  gives `Monoid` and `Inv`), the classes it needs to be stated (`CompactSpace` needs a
  topology), whether it is a property, and the numerals it has (`One` has `1`, `NatCast`
  every numeral from `2`).
* **Entries written for every type** (`Vocab.generic`): nouns, adjectives, notions and
  notation whose types have the parameter `par 0`. When a sentence binds a type, the
  entries whose constants find their classes on it are read at it
  (`Vocab.instancesAt`), as entries of that type. So the reader of noun phrases and the
  elaborator, which look words up by their exact type, read them without a change: a noun
  costs a line.
* **Constants with their needs** (`Vocab.constNeeds`): `mul` needs `Mul (par 0)`.

### Checking while writing stays without Mathlib

`leanify check` decides from the table of classes, by closure, whether a notation is
there: `gh` of elements of a topological space is a finding, with no search in Mathlib.
Lean's own instance search is the authority when the claim is stated. The two can differ
only where the table differs from Mathlib, and `tests/ModelsCheck` checks each line of
the table (`example {α : Type} [Group α] : Monoid α := inferInstance`).

### Structures that the article names

`Let $\tau_1$ and $\tau_2$ be topologies on $X$` binds two variables of the type
`TopologicalSpace X`. A structure that a noun binds with the type has no name, and Lean
finds it; one that the article names is a variable, Lean does not find it, and what is
said names the one it means:

| The article | Lean |
| --- | --- |
| `$U$ is open` (after `Let $X$ be a topological space`) | `IsOpen U` |
| `$U$ is open in $\tau_1$`, `$U$ is $\tau_1$-open` | `IsOpen[τ₁] U` |
| `$\tau_1$ is finer than $\tau_2$` | `τ₁ ≤ τ₂` |
| `the closure of $A$ in $\tau$` | `@closure X τ A` |

`$U$ is open` with only named topologies on `X` is not read: nothing says which is
meant. The same pattern serves two norms, metrics, orders, σ-algebras and measures on
one set; the field has it for topologies so far.

### The translator (`Leanify/Translate.lean`)

A claim about a bound type gets its Lean statement from a program, the translator, with
one rule for each construction of the core language:

* a binder of a type is `∀ (G : Type)`; a class asked of it is an instance binder
  `[Group G]`;
* a variable of a class type (`τ : TopologicalSpace X`) is an ordinary variable and
  **not** an instance;
* a constant of the vocabulary is the Lean declaration that the vocabulary names, at the
  types of the term, and the classes in its signature are found by Lean among the
  instances that the binders bound and Mathlib's;
* a set is a `Set X`, an element of it `x ∈ U`; a set built from sets is written `U ∩ V`,
  `Uᶜ`, `Set.univ` where that is the same set by definition (the translator checks it);
* everything else is the Lean construction of the same name.

It is deterministic, it makes no choice (the compiler has fixed the term) and proves
nothing. Where Lean does not accept what it writes, it reports that and writes no
statement.

**What is trusted.** The statements of the claims about the fixed types are tied to
the meaning function `denote` by `rfl`, checked by the kernel, as before. The statement
of a claim about bound types is what the translator writes: `denote` has no meaning for
it. In the certificate this is explicit and in one place: the model of the article has
the translator's statements (`Model.typedClaims`, `Model.typedDefs`), and `Doc.holds`
takes them for exactly the claims that the compiled document marks
(`Doc.typedClaims`). Everything else in the certificate is as it was: premises, ranks,
the audit of what a proof may use.

**What keeps it honest.** It is small (some 300 lines of rules), and
`tests/Types/Statements.lean` compares the statement of every claim of the test article
with the statement written by hand in Mathlib's words, by `rfl`, and proves a number of
them by Mathlib's own lemma (`mul_inv_rev`, `IsClosed.isCompact`, `dist_triangle`).

A kernel-checked tie for these claims too, by a `denote` that binds types and their
instances, stays possible and is not needed for anything above: it would replace the
trust in the translator by a longer proof, and can be built beside it.

## What the first version does not do

* **Definitions about a bound type** (`An element $g\in G$ is called central if …`) are
  about that letter with those classes: they take the type as an argument in Lean
  (`central : {G : Type} → [Group G] → G → Prop`), and are read where the same letter is
  bound with the same classes. A notion used for another group `H` needs the definition to
  be generalized over its type.
* **Maps between two types** (`$\varphi\colon G\to H$` a homomorphism, `$f\colon X\to Y$`
  continuous): entries with two type parameters are not read yet.
* **Types built from types** (`Subgroup G`, `G →* H`, `X × Y`): subsets are sets
  (`Set X`), with a property where Mathlib has a type.
* **Types that depend on numbers** (`Fin n → ℝ`, `ZMod n`, matrices): they keep the
  encoding of their fields.
* **The names of variables** in the Lean statements are `x`, `y`, `z`, not the article's
  letters (the types have their letters).
* **`structures` itself** is as it was: an article that names both fields is read by the
  one whose words fit.

## Order of work

0. **A Mathlib that the work is built against.** Done for these sessions: the parts of
   Mathlib that the repository imports are built, so that `Denote`, `Readable`,
   `Certify` and the models are compiled and the test articles certified where the work
   is done.
1. **One sentence, end to end.** Done, with the field `types` and `tests/Types`:
   27 claims and a definition about groups, rings, fields, topological and metric spaces
   and two topologies on one set, from the article to the certificate.
2. **Maps and definitions for every type**: entries with two type parameters, and
   definitions of the article generalized over their types.
3. **The field `structures` on this core**, its test articles unchanged in what they
   read.
4. **Nouns of the sample**, a line each: normed, Banach and Hilbert spaces, modules over
   a ring, graded rings and modules, measurable spaces and measures on a type, orders.
   Measured on the sample: the results whose first sentence is read.
5. **Types that depend on numbers**, and with them vectors, matrices and random vectors
   as Mathlib has them.

## Risks

* **Two checkers.** The table of classes and Lean can disagree; the generated check
  bounds this to the lines the table does not have.
* **A different structure than meant.** Lean finds one instance of a class on a type. The
  rule of one structure of each kind and the named structures keep the choice with the
  article; an instance that Mathlib has for a type of its own (`ℝ`, `ℕ`) is Mathlib's.
* **Messages.** Where Lean refuses a statement, the finding has Lean's words and the
  term; it should be in the words of the article.
* **Universe.** `∀ (G : Type)` is every group whose elements form a small type.
* **Mathlib moves.** Class names change; the generated check finds it at the next build.
