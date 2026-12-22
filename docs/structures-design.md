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

and four constructions of terms: `constAt i tys` (a constant of the vocabulary at
types: the multiplication of `G`), `inst c` (a structure of the class `c` is there),
`numAt n t` (the numeral `n` as an element of `t`) and `globAt i σ` (a definition of the
article at other types than its own: `central` of the elements of `G`, at `H`).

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
  vocabulary of a state as a constant, each list as it stands, and a list without new entries
  as the constant of the state before (`defineNext` in `Leanify/Meta.lean`). The kernel computes the entries of a type where the
  sentence binds it, compares them with those written down, and reads them as they stand in
  every sentence after it.
* **A noun without a signature is said of a subject**: `$f$ is a homomorphism` is the noun
  of the type of `f`, among the nouns `homomorphism` of all pairs of types
  (`St.subjTyPreset`). `Let $f$ be a map.` has neither and is a finding that asks for the
  signature.

### Definitions for every type

`Let $G$ be a group. An element $g\in G$ is called central if …` is a definition about
the type `G`. In the core it is a term in which the type is free, `fun g : tvar n => ∀ h :
tvar n, g * h = h * g`: a type that the result binds is **no parameter** of a definition
(`Elab.stripKinds`), and what the result asks of it beyond its classes (`finite`) becomes
part of the domain of the first argument, or of the statement where the definition is a
notion of the type itself. In Lean the definition takes its types and the classes they
were bound with as its first arguments (`central : {G : Type} → [Group G] → G → Prop`).

A use at the same type is `glob i`, and at another type `globAt i σ`, where `σ` says which
type stands for each type of the definition. Which type is read from the objects:

* the types of the arguments are matched with those of the definition (`Ty.matchTvars`:
  `h : H` where the definition has `g : G` gives `G ↦ H`; a map `g : Y → Z` where it has
  `f : X → Y` gives `X ↦ Y`, `Y ↦ Z`), where the definition is applied (`Elab.applyAllD`),
  so that every wording that applies a definition has it;
* the other type has to have the structures of the definition: each class that the type of
  the definition was bound with is given by a class of the other type (`Group` by
  `CommGroup`; `Vocab.givesClass`, the table that `tests/ModelsCheck` checks). Otherwise
  the finding names the definition, the structure and the type;
* a numeral names no type: it is an element of the one type in force with the structures,
  and with two such types the sentence is not read.

In Lean, `globAt i σ` is the same definition at the Lean types of `σ`, and Lean finds the
classes (`@central H _ h`). A **notion of a type** (`A ring $R$ is called reduced if …`)
is a definition without arguments, a statement in which the type is free; its Lean
definition takes the type explicitly (`reduced : (R : Type) → [Ring R] → Prop`), since no
argument names it. It is a statement about the structure that the type was bound with:
the classes are instance arguments, and never `∃` a structure. The article's words for
its definitions are entries of its vocabulary written for every type (`Vocab.generic`,
with `Vocab.globNeeds` for the classes): a notion of a type is an adjective or a noun of
types (`a reduced ring`, `a domain`), a notion of two objects a noun or a phrase of the
objects of every type with the structures.

### A class at two types of the article

`Let $K$ be a field and let $V$ be a vector space over $K$` binds `V` with the classes
`AddCommGroup V` and `Module K V`: the second is a class over another type that the article
bound. In the table of classes it is one whose argument before the type is `par 1`
(`TyCon.args`), with the classes that this other type has to have (`argNeeds`: a ring). The
noun names the other type after `over` or before itself (`a $K$-vector space`), and the
class is stated at it where the type is bound. Nothing else changes: the type is the same
type where it is bound again with the same letter over the same field, a property over the
field is a class at both (`Module.Finite K V`), and the translator writes `[Module K V]`
after `[AddCommGroup V]`, with `K` bound before `V`.

Notation between the two types is read like the words about maps: an entry with the two
parameters `par 0` (the module) and `par 1` (the scalars), read for this pair of types when
the module is bound (`av` is `a • v`, `\dim V` is over `K`). A map between two modules over
the same ring has an entry with three parameters, the two modules and the ring
(`IsLinearMap K T`), read when the map is read and both have a class over the same type.
A definition of the article about `V` over `K` is used at `W` over `F`: the types of the
definition that no argument names are read from the classes of the ones that are named
(`Module K V` at `W` is `Module F W`).

A class over another type gives the classes over that type that its entry names: `Algebra
K A` gives `Module K A`, `NormedSpace ℂ X` gives `Module ℂ X`, so the words about modules
are read of an algebra and of a complex normed space, and Lean finds the module where the
claim is stated.

### The complex numbers as scalars

A space over the complex numbers is bound with a class at the type `ℂ` (`NormedSpace ℂ X`:
the class of the table whose argument is `par 1`, at the field's base type for `ℂ`, which
has the classes of the real or complex numbers, `RCLike`). The field `types` declares this
type, and so does the field `complex`; a type that two fields declare with the same name
and the same Lean type is one type of the vocabulary that has both (`Vocab.sameType`, in
`Vocab.append`). So with `types` alone a complex space has its norm, its sequences and its
subspaces, and with both fields its scalars are complex numbers with their arithmetic, and
the inner product (`innerOver`, with values in the scalars) is one of them.

### Sequences in a type

A sequence of elements of a type (`Let $(x_n)$ be a sequence in $X$`) is a variable
`x : ℝ → X`, a function of the numbers that is meant at the natural numbers, as a sequence
of real numbers is in the core; `x_n` is `x n`, and a claim that names a term asks that its
index is a natural number. Mathlib's notions of a function `ℝ → X` would speak of its other
values, so the field has its own constants for sequences, each Mathlib's notion of
`fun n : ℕ => x n` (`Leanify/Library/TypesModel.lean`): `SeqTendsto x a` (`Filter.Tendsto …
atTop (nhds a)`, of a topological space), `IsCauchySeq x` (`CauchySeq`, of a metric space),
`SeqBounded x`. The entries about maps between two types are not read for a sequence: its
domain is no type of the article. `$x_n\to a$` and `$\lim_{n\to\infty}x_n=a$` of terms
that are elements of a bound type are `SeqTendsto` of the function of the index (the
sequence itself where the terms are its own); the function is meant at the natural numbers
(`Tm.lam` with the domain `isNat`), so it asks nothing of the other indices.
`tests/TypeSeqs` proves sixteen such claims from Mathlib.

### What the structure of a type is said to be

`Let $G$ be an abelian group` binds `G` with the class `CommGroup`: the noun gives the
structure. `$G$ is abelian`, said of a type that is bound as a group, cannot give it
another one: it is the statement `∀ a b : G, a * b = b * a` about the multiplication that
`G` has. Such a word is a modifier of types whose predicate is a statement and no class
(`abelian`, `commutative` in `Generic.kindMods`), read by `Doc.kindProperty` at a type
whose structure has what the statement names.

### Two types in a relation

`$G$ is isomorphic to $H$` is a statement about the two types, which no object names: a
constant of type `prop` whose classes are at `par 0` and `par 1` (of modules also at `par
2`, the ring of the scalars), `Tm.constAt c [G, H]`. Its words are a modifier of types with
a variable (`isomorphic to $v$` in `Generic.kindMods`), one for each kind of structure that
the words are said of; the one whose classes both types have is the meaning, and none or
several are a finding (`Elab.typeRel`, from the words in `Doc.kindRelation` and from
`G\cong H` in a formula). The Lean meanings are Mathlib's (`Nonempty (G
≃* H)`, `R ≃+* S`, `V ≃ₗ[K] W`, `X ≃ₜ Y`, `X ≃ᵢ Y`); the translator writes the constant at
its types, as every constant at types, and `tests/TypeMaps/Statements.lean` compares the
statements with Mathlib's.

A claim about types keeps the binders of the result that say something about these types
though the claim does not name them (`Doc.usedBinders`): a binder that is about a type of the
claim and may have no value, since it has a condition or is of a type that is not known to
have an element (`hasElement`: a set, a space, a category may be empty; a group, a nonempty
set, an abelian category are not). `Let $\varphi\colon G\to H$ be an isomorphism. Then $G$ is
isomorphic to $H$.` would otherwise claim that any two groups are isomorphic, and `Let $C$ be
a pre-galois category and let $E$ be a fibre functor over $C$. Then $C$ is a galois category.`
that every pre-galois category is one. The other types of such a binder are kept too, with
their conditions, and then the binders about these, until nothing is added. Two kinds of
binders are left out when the claim does not use them: those about nothing that the claim is
about (`Let $a>0$.` in a claim about a group), and those of the running text (`Throughout, let
$f\colon X\to X$ be a map.`), of which a result has only what it uses. Leaving out a hypothesis
makes a claim stronger, never weaker.

### Subgroups, ideals and subrings

A subgroup of a type that the article binds is a **subset**, as a subspace is: `H : Set G`
with the hypothesis `∃ K : Subgroup G, ↑K = H` (`Leanify.Types.IsSubgroup`). So everything
that is said of sets is said of it (`g ∈ H`, `H ∩ K`, `H ⊆ K`, `φ(H)`, `|H|`), and no type is
built from a type. In the Lean statement a variable for a subgroup is Mathlib's (`∀ (H :
Subgroup G)`, `∀ (N : Subgroup G) [N.Normal]`, `∀ (I : Ideal R)`: a rule of the translator,
below), so a proof has the subgroup and uses its lemmas; where a set that is not a variable
is said to be a subgroup (`$H\cap K$ is a subgroup`, `the center of $G$`), the statement
says it with the constant (`IsSubgroup (↑H ∩ ↑K)`), and a proof gives Mathlib's subgroup
with that set (`⟨H ⊓ K, rfl⟩`). `tests/TypeSubs` reads 45 claims so, compares each with the
statement written by hand and proves each from Mathlib (Lagrange's theorem is
`Subgroup.index_mul_card`).

* **A noun that means something else in each set is said of the set that the sentence
  names.** `N` is a normal subgroup *of `H`* when the conjugation by the elements of `H`
  keeps it (`IsNormalIn H N`), an ideal *of a subring `S`* absorbs the products with the
  elements of `S` (`IsIdealOf S I`), a unit *of `S`* has its inverse in `S`, a proper
  subgroup *of `H`* is not all of `H`. Reading these as "a normal subgroup of `G` that lies
  in `H`" would be another statement. Of the whole type they are Mathlib's notions, by a
  lemma of the model (`isNormalIn_univ`, `isIdealOf_univ`, `isPrimeIdealOf_univ`,
  `isMaximalIdealOf_univ`, `isUnitIn_univ`).
* **Said of a subject without the complement, the noun is said of the whole type** (`$N$ is
  a normal subgroup`, `$x$ is a unit`): the subject has a type. In a binder the letter has
  none yet, and the complement gives it; without one the finding asks for it.
* **Numbers are Mathlib's**: `|G|` and `the order of $G$` are `Nat.card`, the order of an
  element `orderOf`, `[G:H]` `Subgroup.index` (`Subgroup.relIndex` in a subgroup), each `0`
  where it is infinite. `[G:H]` asks that both sets are subgroups (the claim is meaningful
  if they are). A noun of types takes a number after it (`a group of order $n$`,
  `Generic.kindMods` with a slot of a real number): the statement `Nat.card G = n` about
  the type, a hypothesis of the binder.
* **What is said of a type is said of its structure** where the vocabulary has the words
  for one (`$G$ is finite`: the class `Finite G`), and the same words of a subset are a
  property of the set (`$H$ is finite`: `H.Finite`). Before, a word that subsets have too
  was said of the type as the set of its elements (`IsCompact (Set.univ : Set X)`); now
  `$X$ is compact` is `CompactSpace X`.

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
* a variable for a subset that has a structure is a variable for the structure: `∀ H : Set
  G, IsSubgroup H → φ H` is written `∀ H : Subgroup G, φ ↑H`, and a normal subgroup, a
  prime or a maximal ideal of the whole type gets Mathlib's class (`∀ (N : Subgroup G)
  [N.Normal], …`, `∀ (P : Ideal R) [P.IsPrime], …`); `∃ H : Set G, IsSubgroup H ∧ φ H` is
  written `∃ H : Subgroup G, φ ↑H` in the same way, and `x ∈ ↑H` is written `x ∈ H`. The
  hypothesis is one that the vocabulary names a theorem of its model for
  (`Vocab.constStruct`: `isSubgroup_iff`, `isNormalIn_univ`, `isIdealOf_univ`,
  `isPrimeIdealOf_univ`, `isMaximalIdealOf_univ`, `isSubring_iff`), of the form `c H ↔ ∃ K
  : S, P K ∧ ↑K = H`; with it the two statements are equivalent by logic alone. The rule
  applies where the theorem does, which the translator asks Lean: an ideal of a ring that
  is not commutative stays a set (Mathlib's `Ideal` is a left ideal there), and so does a
  subgroup that is normal in another subgroup;
* the type that `$G/N$` binds is Mathlib's quotient. The reading binds a type `Q` and a map
  `π : G → Q` with the hypothesis that `π` is a surjective homomorphism whose kernel is `N`;
  the kernel is said by a constant that only this notation writes (`quotKer`,
  `Vocab.constBuilt`), with a theorem of the model, `IsGroupHom mk ∧ Function.Surjective mk
  ∧ quotKer mk = ↑K` for `mk : G → G ⧸ K` (`quotientGroup_built`, `quotientRing_built`).
  Where `N` is the set of such a `K` (a variable for a normal subgroup or an ideal, by the
  rule above), the statement is written for `G ⧸ K` and `mk`: the classes of `Q` are
  Mathlib's instances, and the hypotheses that the theorem gives are left out. That is
  what the notation means, and the reading with `Q` and `π` implies it by taking Mathlib's
  quotient. A sentence that binds such a group in words (`Let $Q$ be a group and let
  $\pi\colon G\to Q$ be a surjective homomorphism with $\ker\pi=N$.`) says its claim of
  every such group, and stays so;
* a variable for an equivalence relation is a `Setoid`, by the rule for sets with a
  structure (`Equivalence r ↔ ∃ s : Setoid α, s.r = r`, `isEquivalence_iff`); and the
  type that `$X/{\sim}$` binds is Lean's `Quotient s` with `Quotient.mk s`, by the rule
  for `$G/N$`: the reading binds a set `Q` and a surjective map `π : X → Q` with the
  hypothesis that two elements have the same value where they are related, said by a
  constant that only this notation writes (`relKer`), with the theorem
  `Function.Surjective (Quotient.mk s) ∧ relKer (Quotient.mk s) = s.r`
  (`quotientSetoid_built`). By a relation that is no such variable (one that the article
  defines) the second theorem of the constant applies, `quotientRel_built (h : Equivalence
  r)` for `Quotient ⟨r, h⟩`: its argument `h` is a proposition that nothing gives, and
  becomes a hypothesis of the statement. The reading asks for the same proposition as what
  makes the claim meaningful;
* the type that a set binds as the domain or the codomain of a map (`$f\colon A\to Y$`,
  [writing](writing.md)) is Lean's subtype. The reading binds a type `S` of the class
  `Incl X S` (a type with a map into `X`, its inclusion `ι`; `X` is the type of the objects
  of the set, which may be sets themselves) with the hypothesis that `ι` is injective and
  that its values are the elements of `A`; the hypothesis is said by a
  constant that only this reading writes (`IsDomainOf`, `Vocab.constBuilt`), with a
  theorem of the model: `IsDomainOf (ι : ↥A → X) A` for the inclusion `Subtype.val`
  (`subtype_built`). The statement is written for `↥A` (for `↥K` where `A` is the set of a
  variable `K` for a subgroup, an ideal or a subring, by the rule above), with
  `Subtype.val` for `ι` (`↑a`), and the hypothesis that the theorem gives is left out. The
  reading with `S` and `ι` implies it by taking the subtype, and every such `S` is the
  subtype up to a bijection that commutes with the inclusions. The constant of the
  inclusion is named by the vocabulary (`Vocab.constIncl`): the elaborator writes it
  around every variable and every value of a map whose type is such a domain, and takes
  it off where an element of the domain is asked for; it never puts an object of `X` into
  the domain;
* the type that `$X\times Y$` binds for two types of the result ([writing](writing.md)) is
  Lean's product. The reading binds a type `P` of the class `Pairs X Y P` (two projections
  and a pairing) with the hypothesis that the three make it the product, said by a constant
  that only this reading writes (`IsProductOf`), with the theorem of the model for
  `X × Y` with `Prod.fst`, `Prod.snd` and `Prod.mk` (`prod_built`). The statement is
  written for `X × Y` (`p.1`, `p.2`, `(x, y)`), and the hypothesis that the theorem gives
  is left out. The reading with `P` implies it by taking Lean's product, and every such
  `P` is that product up to a bijection that commutes with the projections. The constants
  are named by the vocabulary by their roles (`Vocab.constIncl`);
* a structure that a domain or a product has from its types (the topology and the distances
  of a subset, the operations of a subgroup or a subring, the operations and the topology
  of a product) is a class of the bound type with the hypothesis that the inclusion, or the
  projections, carry it (`Topology.IsEmbedding ι`, `IsGroupHom ι`, `IsProdTopology π₁ π₂`).
  At Lean's type the class is Mathlib's instance, found by synthesis, and the hypothesis
  is a theorem of the model, with which it is left out; where there is no instance, no
  statement is written;
* a part of a statement that is `True` is left out (`p ∧ True` is `p`; `p → True` and
  `∀ x, True` are `True`): what a subset of the whole type says of its elements;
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
`tests/Types/Statements.lean`, `tests/TypeMaps/Statements.lean`,
`tests/TypeDefs/Statements.lean`, `tests/TypeModules/Statements.lean` and `tests/TypeSeqs/Statements.lean` compare the statement of every claim and definition of
the test articles with the statement written by hand in Mathlib's words, by `rfl`, and prove a number of them by Mathlib's own lemma (`mul_inv_rev`,
`IsClosed.isCompact`, `dist_triangle`, `continuous_def`).

A kernel-checked tie for these claims too, by a `denote` that binds types and their
instances, stays possible and is not needed for anything above: it would replace the
trust in the translator by a longer proof, and can be built beside it.

### The letters of the article in a statement

A claim keeps the letters of the variables that it binds first (`Claim.vars`: those of the
result and of the sentence, in the order of the binders), and the translator names these
variables by them: `∀ (H : Type) [Group H] (a b : H), commutesWith a b → commutesWith b a`
for `Let $H$ be a group and let $a,b\in H$. If $a$ commutes with $b$, then …`. A Greek
letter is the Greek letter, a subscript of digits is written low (`x₁`), primes stay. The
names are those of the article only: a letter that the reading of a sentence made for a noun
phrase without one (`every element of $H$`) is none, and a variable that a formula binds
inside the statement has a letter that no claim of the article uses for a variable, so that
it does not read as one of them. A type without a letter (`There is a trivial group.`,
`Every boolean ring is reduced.`) has a Greek letter, `∃ α inst, trivial α`. The names say
nothing: the statements are the same terms, and the comparisons by `rfl` do not see them.

## What the first version does not do

* **A definition used without an object that names its type** (a function as a value,
  `the map $c$`; a constant of the type) is at the type it was defined with.
* **A definition about a structure that the article names** (`Let $\tau$ be a topology on
  $X$. A subset is called …`) takes the structure by its letter, as before, and is not
  read for another one.
* **Maps from the numbers into a type** (`$\gamma\colon\mathbb{R}\to X$`, a path): the
  entries about maps are read between two types that the article binds, or into `ℝ`.
  (Sequences of elements of a type are read, see below: their notions are the vocabulary's
  own, of the sequence `fun n : ℕ => x n`.)
* **Types built from types** (`G/N`, `R[x]`, `X × Y`, a field extension `L/K`): subgroups,
  ideals and subrings are sets with a property (see above), but a quotient, a ring of
  polynomials and a product are types of their own, and a subgroup is no group that a
  sentence can speak of as one (`Then $H$ is a group.`).
* **Types that depend on numbers** (`Fin n → ℝ`, `ZMod n`, matrices): they keep the
  encoding of their fields.
* **`structures` itself** is as it was: an article that names both fields is read by the
  one whose words fit. Of the 502 sentences of its test article, the field `types` reads
  342 (194 before subgroups, ideals and units were read). The rest waits for the types
  built from types, for a vector space whose field is not named, and for the words of that
  field that `types` does not have yet (field extensions, Sylow subgroups and `p`-groups,
  polynomials, fixed points, geodesic spaces).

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
2a. **Definitions for every type.** Done, with `tests/TypeDefs`: a definition about a
   type is read at every type with the same structures; notions of a type itself, nouns of
   types that the article defines, classes of Mathlib as properties of a type.
3. **The field `structures` on this core**, its test articles unchanged in what they
   read. Begun: subgroups, normal subgroups, ideals, subrings and units, orders, indices,
   the centre, kernels, the characteristic, sums and products of subsets
   (`tests/TypeSubs`); quotients of groups and rings, and a subset as the domain of a map,
   as types built from types ([proposal](types-from-types.md)). Next: polynomial rings,
   field extensions, and the objects that an article builds (the plan is on that page).
4. **Nouns of the sample**, a line each. Done: normed, Banach, inner product and Hilbert
   spaces over the real numbers (`‖x‖`, `c • x`, `inner ℝ x y`, linear maps), and ordered
   sets (`≤`, bounds, least upper bounds, monotone maps); and, with `tests/TypeModules`,
   modules and vector spaces over a ring or a field of the article (a class at two bound
   types: scalar multiples, linear maps, subspaces, spans, bases, the dimension); sequences
   in a type (`tests/TypeSeqs`); algebras over a commutative ring or a field of the article
   (`Algebra K A`, in `tests/TypeModules`); vector, normed and inner product spaces over the
   complex numbers (`tests/TypeComplex`); and, with `tests/TypeKinds`, the kinds of structure
   that Mathlib has as classes: rings and fields by a property, properties of groups and of
   topological spaces, topological groups and vector spaces, normed algebras and C*-algebras
   (`star a`), Lie algebras (`⁅x, y⁆`), lattices, measurable spaces. A property of a type is a
   class that is a statement (`TyCon.prop`); a binder states it as a hypothesis
   (`St.tyProps`), and a noun said of a bound type states the properties that the binder has
   not (`Compile.kindProperty`). Next: graded rings and modules, measures on a type, a real
   normed space as a space over the field of the real numbers.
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
