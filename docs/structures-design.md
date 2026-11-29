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
reads it so today, and `tests/Types` and `tests/TypeMaps` go from the article to a
certificate.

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
  every numeral from `2`). A class may take types before the type it is a structure on
  (`NormedSpace ℝ E`: `args := [real]`), and a noun may give several classes: `a normed
  space` is `NormedAddCommGroup E` and `NormedSpace ℝ E`, as in Mathlib.
* **Entries written for every type** (`Vocab.generic`): nouns, adjectives, notions and
  notation whose types have the parameter `par 0`. When a sentence binds a type, the
  entries whose constants find their classes on it are read at it
  (`Vocab.instancesAt`), as entries of that type. So the reader of noun phrases and the
  elaborator, which look words up by their exact type, read them without a change: a noun
  costs a line.
* **Constants with their needs** (`Vocab.constNeeds`): `mul` needs `Mul (par 0)`.
* **Entries written for two types** have the parameters `par 0` and `par 1`: the maps
  from the one type to the other (`injective`, `continuous`, `homomorphism`, the image and
  the preimage of a set). They are read between two types of the article **when the
  article reads a map between them** (`Elab.ensureMaps`: a signature
  `$f\colon X\to Y$`, a composition `$g\circ f$`, a letter of such a type in a formula),
  once for each pair, and with the classes of both types. A map into a type that is not
  bound, with classes of its own (`Vocab.tyClasses`: `ℝ` is a field and a metric space),
  is read in the same way: `Let $f\colon X\to\mathbb{R}$ be a continuous function`.

### Maps between two types

A map is a function, `f : X → Y`, bound with its signature (`$f\colon X\to Y$`, or `a
map $f$ from $X$ to $Y$`), and what is said of it is Mathlib's notion of functions:

| The article | Lean |
| --- | --- |
| `Let $f\colon X\to Y$ and $g\colon Y\to Z$ be injective maps. Then $g\circ f$ is injective.` | `Function.Injective f → Function.Injective g → Function.Injective (g ∘ f)` |
| `A map $f\colon X\to Y$ is continuous if and only if $f^{-1}(V)$ is open for every open subset $V$ of $Y$.` | `Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V)` |
| `Let $K$ be a compact subset of $X$. Then $f(K)$ is compact.` | `IsCompact K → IsCompact (f '' K)` |
| `Let $\varphi\colon G\to H$ be a homomorphism. Then $\varphi(1)=1$.` | `(∃ ψ : G →* H, ⇑ψ = φ) → φ 1 = 1` |
| `Let $X$ be a nonempty compact space and let $f\colon X\to\mathbb{R}$ be a continuous function.` | `[TopologicalSpace X] [Nonempty X] [CompactSpace X] (f : X → ℝ), Continuous f → …` |

* **A homomorphism is a map that is the map of one of Mathlib's**, where homomorphisms
  are structures of their own (`G →* H`, `R →+* S`). The article's `φ` stays a function,
  so that `φ(x)`, `φ(A)`, `ψ ∘ φ` and `injective` are said of it as of any map, and a
  proof takes Mathlib's homomorphism out of the hypothesis (`obtain ⟨ψ, rfl⟩ := h`) and
  uses its lemmas.
* **The entries of a pair are read only when a map of the pair is.** An article that binds
  ten types has a hundred pairs of them, and reading every entry about maps between all of
  them made the kernel's audit of the test article run out of memory. The state of the
  compiler records the pairs it has read maps between (`St.tyMaps`).
* **In the audit, the entries of a type are computed once.** Binding a type or reading a
  map only adds entries to the vocabulary of the compiler's state. The audit writes the
  vocabulary of a state as a constant: the vocabulary of the state before, with the new
  entries as they stand (`Vocab.plus`). The kernel computes the entries of a type where the
  sentence binds it, compares them with those written down, and reads them as they stand in
  every sentence after it.
* **A noun without a signature is said of a subject**: `$f$ is a homomorphism` is the noun
  of the type of `f`, among the nouns `homomorphism` of all pairs of types
  (`St.subjTyPreset`). `Let $f$ be a map.` has neither and is a finding that asks for the
  signature.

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
  `Uᶜ`, `Set.univ` where that is the same set by definition (the translator checks it),
  and `x ↦ g (f x)` is written `g ∘ f` in the same way;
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
`tests/Types/Statements.lean` and `tests/TypeMaps/Statements.lean` compare the statement
of every claim of the two test articles with the statement written by hand in Mathlib's
words, by `rfl`, and prove a number of them by Mathlib's own lemma (`mul_inv_rev`,
`IsClosed.isCompact`, `dist_triangle`, `continuous_def`).

A kernel-checked tie for these claims too, by a `denote` that binds types and their
instances, stays possible and is not needed for anything above: it would replace the
trust in the translator by a longer proof, and can be built beside it.

## What the first version does not do

* **Definitions about a bound type** (`An element $g\in G$ is called central if …`) are
  about that letter with those classes: they take the type as an argument in Lean
  (`central : {G : Type} → [Group G] → G → Prop`), and are read where the same letter is
  bound with the same classes. A notion used for another group `H` needs the definition to
  be generalized over its type.
* **Two structures said to be isomorphic** (`$G$ and $H$ are isomorphic`, `$X$ is
  homeomorphic to $Y$`): a statement about the types themselves, which no entry is yet
  written for. `there is an isomorphism $\varphi\colon G\to H$` says it.
* **Maps from the numbers into a type** (`$\gamma\colon\mathbb{R}\to X$`), and so
  sequences of elements of a type: a sequence is a function of the numbers that is meant
  on the natural numbers, and Mathlib's notions of functions would speak of its values
  elsewhere.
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
   claims and a definition about groups, rings, fields, topological and metric spaces
   and two topologies on one set, from the article to the certificate.
2. **Maps between two types.** Done, with `tests/TypeMaps`: entries with two type
   parameters, read for the pairs of types that have a map; maps into `ℝ`; the composition,
   the image and the preimage; homomorphisms of groups, rings and monoids.
2a. **Definitions for every type**: definitions of the article generalized over their
   types.
3. **The field `structures` on this core**, its test articles unchanged in what they
   read.
4. **Nouns of the sample**, a line each. Done: normed, Banach, inner product and Hilbert
   spaces over the real numbers (`‖x‖`, `c • x`, `inner ℝ x y`, linear maps), and ordered
   sets (`≤`, bounds, least upper bounds, monotone maps). Next: spaces over the complex
   numbers, modules over a ring of the article (a class at two bound types), graded rings
   and modules, measurable spaces and measures on a type, lattices.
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
