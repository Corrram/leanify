# Types built from types: a proposal

This page proposes how the core reads `G/N`, `R/I`, `R[x]`, `X\times Y` and a subgroup
spoken of as a group. Of it, the second decision below is built (a variable for a set with
a structure is stated as the structure), and so are the quotients of a group by a normal
subgroup and of a commutative ring by an ideal ([writing](writing.md), and the rule of the
translator in the [design](structures-design.md)); `R[x]`, products and a subgroup as a
group are not yet. It was written to be decided on: the
[design of types with structure](structures-design.md) stops at these. In the test
article of `structures` about 20 of the 505 sentences use them, a small part of the 160
that the field `types` does not read yet; their weight is elsewhere: no article about
groups, rings or modules goes far without a quotient.

## What is asked

| The article | The statement a reader of Mathlib expects |
| --- | --- |
| `Let $N$ be a normal subgroup of $G$. Then $G/N$ is abelian if and only if …` | `∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], (∀ a b : G ⧸ N, a * b = b * a) ↔ …` |
| `Then $R/I$ is a field if and only if $I$ is a maximal ideal.` | `IsField (R ⧸ I) ↔ I.IsMaximal` |
| `Let $K$ be a field. Then $K[x]$ is a principal ideal domain.` | `IsPrincipalIdealRing (Polynomial K)` |
| `Then $G/\ker\varphi$ is isomorphic to $\operatorname{im}\varphi$.` | `Nonempty (G ⧸ φ.ker ≃* φ.range)` |
| `Then $X\times Y$ is compact.` | `CompactSpace (X × Y)` |

Three things are new in these. A type is **built** (`Polynomial K`, `X × Y`). A type
**depends on an object** of the article (`G ⧸ N` on `N`). And a subset is **used as a
type** (`φ.range` as a group).

## Why the core does not have them

The core's types are simple: `tvar n` is the `n`-th type that the article binds, and no
type contains a term. That is what makes a type the same type in every sentence (terms
have positions in a scope, types have numbers) and keeps substitution in types trivial.
`G ⧸ N` contains the term `N`. Putting terms into types would make `Ty` and `Tm` one
mutual definition: every function of the core that walks a term (some forty, with their
proofs in `Readable` and `Denote`) would walk types too, and two types would be equal up
to the equality of terms. That is a rewrite of the core for three notations.

## The proposal: a type that the result defines

**A built type is a type that the result binds, with the object it is built from as its
definition.** Where a result first writes `G/N`, it binds one more type `Q` with the
classes that the vocabulary gives it (a group) and its structure map `π : G → Q`, under
one hypothesis that says what it is: `π` is a surjective homomorphism with kernel `N`.
Every later `G/N` of the result is that `Q`, and `\bar g`, `gN`, `g+I` is `π g`.

In the core nothing changes. `Q` is a `tvar` like every other, bound by a binder like
every other; the hypothesis is written with constants that the field has since the last
step (`IsGroupHom`, `Function.Surjective`, `kerOf`). The reader, the elaborator, the scope
rules and the audit read it without knowing that it is a quotient.

**In Lean, the translator writes Mathlib's type where the binder has a definition.** A
binder with a definition is not stated as `∀ (Q : Type) [Group Q] (π : G → Q), …`. The
translator puts Mathlib's object in its place:

| The article | In the core: a bound type with | In Lean |
| --- | --- | --- |
| `G/N`, `the quotient of $G$ by $N$` | `π : G → Q`, a surjective homomorphism with kernel `N` | `G ⧸ Subgroup.normalClosure N`, `QuotientGroup.mk` |
| `R/I` | `π : R → Q`, a surjective ring homomorphism with kernel `I` | `R ⧸ Ideal.span I`, `Ideal.Quotient.mk` |
| `V/W` | `π : V → Q`, a surjective linear map with kernel `W` | `V ⧸ Submodule.span K W`, `Submodule.mkQ` |
| `R[x]`, `the polynomial ring over $R$` | `ι : R → P`, `x : P`, and `IsPolynomialRing ι x` | `Polynomial R`, `Polynomial.C`, `Polynomial.X` |
| `X\times Y` | `p : P → X`, `q : P → Y`, and `IsProduct p q` | `X × Y`, `Prod.fst`, `Prod.snd` |
| a subgroup `H` as a group (`$H$ is cyclic`, `$\varphi\colon H\to K$`) | `ι : T → G`, an injective homomorphism with image `H` | `↥(Subgroup.closure H)`, `Subgroup.subtype` |

The set under the quotient is the normal subgroup, the ideal or the subspace that the set
generates. That is the set itself where it is one, and the claim is meaningful only if it
is (as `[G:H]` asks today that both are subgroups). So no instance is left to find and
no choice is made: `Subgroup.normalClosure N` is normal for every `N`.

### What is trusted

The statement of a claim about bound types is already what the translator writes; the
kernel compares it with nothing. This proposal adds one rule to it: a binder with a
definition is replaced by Mathlib's object. The core's reading (for every `Q` and `π`
with the property) implies the Lean statement by taking Mathlib's quotient for `Q`, and
the model can prove that once for each construction (`quotient_isQuotient : IsGroupHom mk
∧ Surjective mk ∧ kerOf mk = N`). So the trusted step is an instance of what the core
read, not a different statement.

`tests/ModelsCheck` gets a line for each rule of the table: that Mathlib has the classes
the vocabulary says the built type has (`example [Group G] (N : Subgroup G) [N.Normal] :
Group (G ⧸ N) := inferInstance`), and that the structure map has the property of the
core's hypothesis.

### What a proof sees

Mathlib's quotient, with Mathlib's lemmas. `Then $G/N$ is abelian if and only if $N$
contains the commutator subgroup.` is proved about `G ⧸ Subgroup.normalClosure N`, after
`obtain ⟨K, hK, rfl⟩ := isNormalIn_univ.mp h` and `Subgroup.normalClosure_eq_self`, about
`G ⧸ K`.

The alternative reading, the universal property alone (`∀ Q π, …`), needs none of the
translator's rule. It was not chosen because each proof would then have to carry its
statement along an isomorphism from Mathlib's quotient to an arbitrary one, by hand, and
because it is not the statement that a reader of Mathlib expects.

## What it costs

1. **The vocabulary** gets a table of constructions: the notation and the words, the kinds
   of its arguments (a type and a subset; a type; two types), the classes of the built type
   as a rule of the classes of its arguments (`CommRing R → CommRing R[x]`, `IsDomain R →
   IsDomain R[x]`), its structure maps with the core's hypothesis, and Mathlib's type and
   maps. About 40 lines for the six rows above.
2. **The reader** binds the type where a result first writes the notation, once for the
   same arguments, and reads the notation as its letter after that. It is the mechanism of
   the letters of running text (a binder that a sentence adds to its result) and of the
   nouns for tuples (notation read as binders), which exist.
3. **The translator** gets the rule above. Some 60 lines.
4. **Words about the built types**: the degree, the coefficients and the roots of a
   polynomial, `f(a)` as its value, `monic`; the class of an element (`\bar g`), a coset
   (`gH`, which is a subset and needs no built type). These are vocabulary.

Not needed: any change to `Ty`, `Tm`, `Denote` or `Readable`.

## What it does not cover

* **Field extensions** are not built types. `Let $K\subseteq L$ be fields` binds the type
  `L` and a subset `K` that is a subfield, as a subgroup is a subset; `[L:K]` is
  `Module.finrank` over it. That is vocabulary of the kind of the last step, with one new
  binder form, and can be done before or after this proposal.
* **A vector space whose field is not named** (`Let $V$ be a finite-dimensional vector
  space.`) is a question of reading, not of types. It is read where one reading implies
  every other: in a `Let` and in the binder that opens a sentence the space is over a field
  of its own, so the statement is about every field ([writing](writing.md)). Elsewhere, and
  for two spaces in one sentence, the finding stays (name the field): one field for all
  spaces of a result would be a guess.
* **Types that depend on numbers** (`\mathbb{Z}/n`, `\mathbb{R}^n`, `M_n(R)`) could use
  the same mechanism (a bound type with a definition, the number as its argument), and
  are step 5 of the design: they replace encodings that several fields have today.
* **Families of types** (`G_i`, `\prod_i G_i`, `\bigoplus_i M_i`).

## Objects that an article builds

The same mechanism (a type that the result binds, with a hypothesis that says what it is,
which the translator states as the Lean construction) is what a custom object of an article
needs, whatever its subject: the article says which objects there are, when two of them are
the same, and what it writes for them. The order, each step with tests from several
subjects:

1. **A set of objects as a domain.** A set of objects of the article's types as a type of
   its own: its elements, maps on it and into it, quantifiers over it, and the object that
   an element is. Built (below) for a set that the result has bound or that a formula of
   the result names (`Let $S=\{x\in X:…\}$.`): a subset of a type, a set of such subsets,
   with definitions about maps on it, with the elements and the images of its subsets.
   Open: the wording `the set of all …`, a set of maps, a set of numbers, an element of
   the type that is known to lie in the set.
2. **Identification.** The quotient of a type by an equivalence relation, with the
   obligation that the relation is one and that what is defined on classes does not depend
   on the representative. Begun (below): relations as variables, the quotient by a
   relation that the result binds as an equivalence relation, classes, maps on the classes
   that are bound with their values on representatives; a relation that the article
   defines as an object, whose quotient asks for the proof that it is an equivalence
   relation; a map that is defined by its values on representatives, with the claim that
   it is well defined. Open: a relation given in words or as a set of pairs; the class as
   a subset; the quotient of a domain of step 1; `$G/N$` as a case of it (the relation
   `$x^{-1}y\in N$` with the group that the classes are, step 5).
3. **Pairs as a domain.** The product of two types as a type: its elements, their
   components, pairs, maps on it and into it, its subsets, and every construction of
   steps 1 and 2 on it. Built (below) for two types of the result, also a product or the
   real numbers as a factor. Open: tuples of three and more (now by nesting, with
   parentheses), the words for the components, a name for a projection, the structure
   of a product (step 5).
4. **Operations, relations and notation** that the article declares on such a domain.
   Built (below): a binary operation and a relation as a symbol that a sentence binds or
   that the article defines, on every type of the result; what is said of an operation
   (associative, commutative, idempotent, a neutral element); a decoration that the
   article defines; notations that a result declares, read in that result. Open: an
   order or an addition of the article with the vocabulary's symbols (`\le`, `+`), which
   is step 5; operations of other arities; `$x^*$`, `$x'$`.
5. **A class of the vocabulary on such a domain**: the topology that a subset has from its
   space, a subgroup as a group, a structure that the article shows (its obligations are
   the axioms of the class). Built (below): the structures that a subset as a domain and a
   product have from their types; a structure named with the symbols of its notation
   (`Let $(G,\star)$ be a group.`); a relation that is an order. Open: the topology of a
   quotient by an equivalence relation, and `$G/N$` as a case of that quotient with the
   group that the classes are; the claim that an operation makes a set a group, a monoid, a
   ring (stated by Mathlib's structure with that operation), and the structure used after
   that claim.

Outside this plan: recursion on the shape of an object, families of types, categories.

### What a definition of an object is written with

With the five steps an article can say which objects there are. To state its results about
objects of its own (a graph as a symmetric relation without loops, its degrees, a
probability as a quotient of two counts) a preliminaries section also needs, on every type
of the result and whatever the subject:

6. **A notion of relations, operations, subsets and maps**, and a noun for the objects
   that have it (`A relation $\sim$ on $V$ is called a graph on $V$ if …`, `Let $\sim$ be a
   graph on $V$.`). Built (below).
7. **Sums, products and counts over a finite set of elements of a type** of the result
   (`$\sum_{w\in N(v)}f(w)$`, `$\lvert N(v)\rvert$`), and the largest and the smallest
   value over one (`$\max_{p\in H}\lvert u(p)\rvert$`). Built (below) for real terms. Open:
   terms in a group or a ring of the article.
8. **The set of all maps or relations with a property**, as a set that is counted (`the
   set of all graphs on $V$`). Built (below). Open: a set-builder with words in it
   (`\{R\in\mathcal{G}:R\text{ is transitive}\}`).
9. **An integer interval** (`$V\times\{1,\dots,N\}$`, a map on `\{1,\dots,n\}`). Built
   (below) as a set of numbers. A function of numbers on such a set is `injective`,
   `bijective`, `a bijection` between the sets of its signature (the field `realfunctions`).
   Open: these words of a map from such a set into a type of the article; a product of a
   type and such a set as the domain of a map (a family says the same: step 10).
10. **A family of objects, one for each index** (`For every integer $n$ let
   $a_n\colon V\to V$ be a map.`, `For every $v\in V$ let $N_v$ be a subset of $V$.`). Built
   (below) for elements, subsets, relations and maps, with numbers or the elements of a set
   as indices. Open: indices that a noun of the article says, families of types, a family
   in the running text.
11. **Operators and sums as articles write them**: a map beside its object (`$Tv$`,
   `$(Tg)(x)$`), a sum over the elements that a condition says
   (`$\sum_{\substack{v\in V\\ w(v)>0}}w(v)$`, `$\sum_{1\le i<j\le n}$`), a list of binders
   after a claim. Built (below).

## Decisions

Built on 2026-12-03, square matrices: a type built from two types of the article.

*A constructor of two types is read at the pairs of types.* `Let $A$ be a square matrix over
$R$ indexed by $I$.` binds `A : Matrix I I R` (the constructor `SqMatrix`, `cls 184`, marked
`TyCon.pairs`): its entries are read at each pair of types that the article binds, from the
second of them on (`Vocab.pairsAt`), and its noun has two complements (`Noun.arg2`, `over
$R$` and `indexed by $I$`). `$I$` is bound as a `finite index set` (Mathlib `Fintype`,
`DecidableEq`). The determinant, the trace, the transpose (`A^\top`), the conjugate
transpose, the entries, the diagonal, the Hadamard product, the identity matrix, sums,
products and powers, and symmetric, Hermitian, diagonal, nondegenerate and invertible.

*An $n\times n$ matrix is one indexed by a finite type with $n$ elements.* `Let $A$ be an
$n\times n$ matrix over $R$.` is read as the sentence `Let $\@I_n$ be a finite index set with
$n$ elements.` (once in a result for each `n`) followed by `Let $A$ be a square matrix over
$R$ indexed by $\@I_n$.` (`Notation.matrixSizes`). The statement is about every such type,
which implies the one about `Matrix (Fin n) (Fin n) R`: a statement with `Fin n` itself is
open (types that depend on numbers). Open as well: several matrices in one `Let`
(`Let $A,B$ be square matrices …`), rectangular matrices, vectors and `A_{ij}` for entries.

Built on 2026-12-03, simple graphs on a type of the article, by the same mechanism:
`Let $G$ be a simple graph on $V$.` binds `G : SimpleGraph V` (`cls 181`). Adjacency
(`$v$ is adjacent to $w$ in $G$`), cliques, independent sets, vertex covers, isolated and
universal vertices, (pre)connected, complete multipartite, bipartite with parts, the
neighbours and common neighbours of vertices, the complete graph and the star graph, and
containment of one graph in another on the same type (`embeddable in`, `$H$-free`). Open: a
graph on another type than the one it is compared with (a modifier is instantiated at the
types of what it is said of), and a graph that a `Let` defines by a notion (`let $K$ be the
complete graph on $V$`).

Built on 2026-12-03, polynomials over a ring of the article.

*A polynomial is an element of a type that a constructor builds, not of a bound type.*
`Let $f$ be a polynomial over $R$.` binds `f : Polynomial R`, as `Let $\tau$ be a topology
on $X$.` binds `τ : TopologicalSpace X`: the type is a constructor of the vocabulary at the
ring (`cls 180`), and no type is bound for `R[x]`. Its notation is the vocabulary's methods
at that type (`f+g`, `fg`, `-f`, `f^n`, `f(a)` for the value at an element of the ring), so
that a type built by a constructor is a type of the vocabulary for arithmetic where it has
methods (`Elab.ownTy`). What is said of polynomials (monic, separable, irreducible, split,
the degree, the coefficients, the composition, division by a monic polynomial, the
cyclotomic and the Pochhammer polynomials, the minimal polynomial of an element of an
algebra) is vocabulary with Mathlib's meaning. Open: `R[x]` as a ring that the article
names (`$K[x]$ is a principal ideal domain`), the variable `x` as a polynomial, `(f+g)(a)`
(read as a product), and polynomials over a ring of the vocabulary (`\mathbb{Z}[x]`).

Built on 2026-12-01, a map beside its object and sums with conditions (step 11).

*Juxtaposition is a value only where it is no product.* `$Tv$` is `T(v)` where `T` is a map
of objects that are no numbers and `v` is an object of its domain: a product of the two
does not exist, so the printed text has one meaning. Two maps side by side are the
composition under the same test, that the values of the first have no product: for maps of
a group `$fg$` could be the product of the values, and is not read. A set beside an element
(`$Hg$`) stays unread: it is a coset, which is another construction.

*A sum with conditions is a sum over a set.* `\sum_{conditions}e` is the sum over the set
that `\max_{conditions}` is over, with one difference: a letter that inequalities bound is
an integer whatever its name, since a sum over the real numbers of an interval has no
meaning (`\sum_{0\le b<d}` is `\sum_{b=0}^{d-1}`). The sum is defined where the set is finite. In `\sum_{1\le i<j\le n}` the
second letter is an index where nothing binds it, since the formula has no meaning
otherwise, and a bound of the first where something does.

Built on 2026-12-01, families of objects (step 10) and the largest value over a set of a
type (step 7).

*A family is a function of its index.* `For every integer $n\ge1$ let $a_n$ be a NP.` binds
one variable `a : ℝ → T`, where `T` is the type of one such object (read with the index
bound), and what the phrase says of one member is a hypothesis at every index. The indices
are kept as the formulas that say them, so that the member `a_k` is defined exactly there:
`a_0` of a family for `n\ge1` is a term without a meaning, and the obligation of the claim
shows it, as `x_{n+1}` of `x_1,\ldots,x_n` does. With the elements of a set as indices
(`For every $v\in V$ let $N_v$ be …`) the function is of that type and every member is
defined. The indices are numbers or elements that a formula or a noun of numbers says: a
noun of the article (`for every subgroup $H$ of $G$`) would make the member at an object
that is no such thing a value that nothing fixes, with no formula to ask for; it is a
finding.

*The largest value over a set of a type is the one over its values.* `\max_{p\in H}e` is
the largest element of the set of the values of `e` at the elements of `H`, a set of real
numbers, as over a set of numbers: no new constant. It is defined where that set has a
largest element, which is part of what the claim needs and its proof shows.

Decided and built on 2026-12-01: a notion takes the variables of its result that it names.

*Before.* `Let $H$ be a subgroup of $G$. An element $g\in G$ is called good if $gh=hg$
for all $h\in H$.` was read `good g ↔ ∃ H, …`: good for some subgroup, which every
element is. A notion of two objects refused a third variable.

*Now.* A variable of the result that the condition of the notion names is a parameter of
the notion: `good H g`. Where the word is used, the parameter is the variable of that name
in force, as the variables of a defined function are (`$N(v)$` is `N(\sim,v)` for the
`\sim` in force); with no such variable bound the sentence is a finding and is not read.
What the binder of a parameter says of it (`H` is a subgroup) is a conjunct of the notion.
A variable that the condition does not name is hidden as before; so is one that only the
noun phrase of the object names (`an element $g\in G$` of a group that is a set of the
field `structures`), so `Let $h\in H$ be an involution.` still says it of an element of
another group. The meaning of a notion changes only where its condition names a variable,
which is where the old reading said less than the article.

*The same letter.* The parameter is found by its letter. A sentence that uses the word
where another object has that letter is read with that object, as for a defined function;
its type has to fit, or the sentence is not read.

Built on 2026-12-01, the integers from one number to another (step 9).

*An integer interval is a set of numbers, not a type.* `\{1,\dots,n\}` is the set of the
integers `i` with `1 ≤ i ≤ n`, as `\{i\in\mathbb{Z}:1\le i\le n\}` is. Numbers are real
numbers in every reading, so nothing depends on `n` in a type: `$V\times\{1,\dots,N\}$`
is the set of the pairs in `V × ℝ` whose second component is such an integer, a map into
`\{1,\dots,n\}` is a map into the numbers with these values, and a map on it is a map on
the numbers that the article means at these integers. With that, the one new thing is the
notation; every construction for a set of numbers reads it.

Built on 2026-12-01, sets of relations, of maps and of subsets (step 8).

*The entries for every type are read at a type of relations or maps.* A set of graphs on
`V` is a `Set (V → V → Prop)`. What the vocabulary says of a set of elements of every type
(its number of elements, that it is finite, its subsets, sums over it) is said of it too:
the entries that are written for every type are read at the type of the relations, of the
maps, of the subsets, when a set of them first occurs (`Elab.ensureSetOf`), with no
structure, since such a type has none from the article. Nothing is new in the vocabulary or
in what is trusted: the constants are the same ones, at another type.

*The elements of a set with a condition.* `the set of all $R\in\mathcal{G}$ such that …` has
two readings, which say the same. With a formula as its condition it is the set `H` with
`R ∈ H ↔ R ∈ G ∧ φ`. With a clause in words it is a subset `B` of `G` and the hypothesis
`∀ R ∈ G, R ∈ B ↔ clause`: the binder of a set cannot contain a clause, and a hypothesis
can. A statement about `B` under this hypothesis is a statement about the set of these
elements, since the hypothesis determines `B`.

Built on 2026-12-01, sums and products over a finite set of elements of a type (step 7).

*The sum is Mathlib's `finsum` over the set.* `$\sum_{v\in A}f(v)$` for a set `A` of
elements of a type of the result is a constant of the vocabulary at that type, whose Lean
meaning is `∑ᶠ v ∈ A, f v`; over all elements of a type the set is `Set.univ`. Mathlib
defines this sum for every set, with the value `0` where infinitely many terms are not `0`,
and an article means nothing by a sum over an infinite set: the notation has a domain, that
the set is finite, so a claim with it is meaningful only there, as for a sum over a finite
set of real numbers. The terms are real numbers.

*A property that a result asks of its type is part of a notion defined there.* `Let $V$ be
a finite set. A graph $\sim$ on $V$ is called $d$-regular if $\lvert N(v)\rvert=d$ for all
$v\in V$.` A structure of the type (a group) is found in the constants that the definition
uses, and the notion is one of every type with it. A property (`Finite`, `CompactSpace`) is
named by no constant, and the definition may need it all the same: `N` is defined for a
finite `V`. So the property is a conjunct of the notion, `regular r d ↔ Finite V ∧ …`: the
definition is well defined, since what it needs holds where it says anything, and it claims
nothing of an infinite `V`. This holds for the three forms of such a definition (the subject
as a noun phrase, as a variable of the result, and a notion of two objects). Before, the
property was dropped, and the obligation that the definition is well defined could not be
proved.

Built on 2026-12-01, notions of relations, operations, subsets and maps (step 6).

*A notion of an object of the result's types is a predicate at every type.* `Let $V$ be a
set. A relation $\sim$ on $V$ is called a graph on $V$ if …` defines `graph : {V : Type} →
(V → V → Prop) → Prop`, as a notion of the elements of a type is defined (`An element
$g\in G$ is called central if …`): the subject is read with the variables of the result,
and the type is not hidden in the notion. Nothing new is trusted: the definition is a
definition of the article, and the Lean statement has it as one.

*The noun of such a notion stands for the noun of its subject.* After `is called a`, the
name is a noun for these objects. It has no meaning of its own: `a graph $\sim$ on $V$` is
read as `a graph relation $\sim$ on $V$`, the notion said of an object of the noun that
the definition names its subject with, so the name takes every complement and signature
that this noun takes (`a blob $B$ of $X$`, `a flip $f\colon V\to V$`), and `$\sim$ is a
graph` says the notion of `\sim`. A name that the vocabulary of another field has (`graph`
in `graphs`) is the article's where the article defines it.

*`is ADJ NOUN of $X$`.* What is said of an object by a noun with its complement and words
before it (`$B$ is a finite subset of $X$`) is the noun phrase with its modifiers, where the
words before `of` are no phrase of the vocabulary themselves.

*Not so.* `there is no $x\in A$ with $φ$` is `¬∃ x ∈ A, φ`; `x\not\sim y`, `x\nsim y`,
`a\not\le b` are the negation of the one relation.

Built on 2026-12-01, structures on built types (the first part of step 5).

*What a built type has from its types is in a table.* A constant of the vocabulary that is
said of maps between two types of one class has a role (`Vocab.constIncl`): `induced` (an
embedding of topological spaces, an isometry) is said of the inclusion of every domain;
`induced carrier` (a homomorphism of groups, of rings) of the inclusion of a domain whose
set the result has bound with a constant of the role `carrier` for that class (a subgroup,
a subring), and of the two projections of a product; `product structure` (the product
topology) of the two projections together. A domain or a product is bound with each class
that such a constant names and that its types have, and with the hypothesis that the
constant holds. That hypothesis says which structure it is: there is one topology on a
subset for which the inclusion is an embedding, and one group on a product for which both
projections are homomorphisms. The reader names no class and no constant; a structure
without such a constant is not on the built type (a distance on a product, which is the
article's to choose). A class that another of them gives is not bound a second time (a
subset of a metric space has its distances, and its topology from them).

*The translator.* A class of a built type is Mathlib's instance at Lean's type (`↥A`, `↥H`
for a variable for a subgroup, `X × Y`), found by instance synthesis, and each hypothesis
with one of these roles is a theorem of the model about that type
(`Leanify.Types.subtype_embedding`, `subgroup_incl_hom`, `prod_topology`, …), with which it
is left out. Where Lean has no instance (a set that is not a variable for a subgroup), no
statement is written.

*Operations on elements of a domain.* A variable of a domain is read as the object that it
is. Of elements of one domain that has the notation itself, an operation with a value in
the type is the operation of the domain, and its value the object of that element
(`ι (a * b)`): the two are the same object since the structure is the induced one, and
the value is then known to lie in the domain, so `$f(ab)$` is read for a map `f` on a
subgroup.

*A structure named with its symbols* (`Let $(G,\star)$ be a group.`) is the sentence with
the letter alone, and for each symbol a notation (`Elab.SymMacro`) for the notation that
the class is written with (`TyCon.carried`: the multiplication of a group; the addition,
then the multiplication, of a ring; the order). The notation is that of the type: it is
read between elements of it, or of a subset of it as a domain. A notation that a result
declares comes before a definition of the article with the same symbol.

Built on 2026-11-30, operations, relations and notation of the article (step 4).

*A symbol without a meaning.* The formula grammar has two lists of symbols that mean
nothing by themselves: infix operation symbols (`Math.opSyms`: `\star`, `\bullet`,
`\odot`, …) and relation symbols (`Math.relSymTable`: `\preceq`, `\simeq`, …, beside
`\sim`). `$x\star y$` is the symbol applied to two arguments, `$x\preceq y$` a relation of
a chain, and alone or in braces the symbol is a name (`$\star$`, `${\preceq}$`). The
elaborator looks the name up as it looks up a letter: a variable of the result, or a
definition of the article. Nothing about operations is special after that: an operation is
a map, a relation a predicate, and the quotient, the classes and the `Setoid` of step 2
are those of any relation symbol. A symbol that names nothing is a finding, never a guess.
The symbols that the vocabulary reads (`\circ`, `\oplus`, `\otimes`, `\wedge`, `\cdot`,
`+`, `\le`) keep its meaning.

*Precedence.* An operation symbol stands between two products: `$g\star hk$` is
`g ⋆ (hk)`. Next to another operation symbol, or as an operand of a sum, a term with an
operation symbol is read only in parentheses: the parser sees from the tokens whether it
had them, and marks the term where it had none. The reading does not use associativity
that the article states, so `$x\star y\star z$` takes parentheses also for an associative
operation. For a notation (`We write $x\star y$ for …`) a product beside the symbol takes
parentheses too: nothing says how strongly a new sign binds.

*Said of an operation.* `associative`, `commutative`, `idempotent` and `a neutral element
of $\star$` are written out as their statements about the operation, as `reflexive` is for
a relation: no class of Mathlib is bound, so nothing is assumed beyond what the words say.
A structure that the operation gives the set (a monoid, a group) is step 5.

*Defined.* `For $x,y\in X$ we define $x\odot y\coloneqq …$` defines the symbol as a
function of two arguments, by the reading of a definition, once the symbol is a name; `Define a binary operation
$\bullet$ on $X$ by …` is rewritten to that form, as `Define a relation … by …` is to a
definition of the set of related elements. A decoration over the variable of the sentence
(`For $x\in X$ let $\tilde{x}=…$`) is rewritten to the decoration applied to the variable
and defines the decoration as a map; over a variable, a decoration with such a definition
is that map.

*Notations are of the result that declares them.* A notation (`We write $x\preceq y$ if
$f(x)=f(y)$.`) is a rewriting of tokens, and its right side names variables. Declared in a
theorem, a lemma or a proof, it was kept for the rest of the article, and in a later result
its right side was read with whatever that result calls `f`. It is now read in the result
that declares it and in the proof of that result. Notations of the running text, of a
definition, a remark or an example are of the article, as before.

*A notation for a symbol between two terms* (`We write $x\star y$ for $m(x,y)$.`, of an
operation or a relation symbol without a meaning of its own) is no longer a rewriting of
tokens, which took one token or one group on each side (`$2x\star 0$` was `2(x ⋆ 0)`,
`$x\star y^2$` was `(x ⋆ y)^2`). It is kept as the formula of its right side
(`Elab.SymMacro`) and put in where the formula grammar has read the two terms, so they are
the terms that a bound or a defined symbol has. The variables that its right side names
count as used by a sentence that writes the symbol (`Compile.symUses`), as the symbol of a
bound relation does.

*Variables of the text in a result.* A variable of the running text that a sentence of a
result uses becomes a variable of the result, before its own. Where an earlier sentence of
the result had taken the type from the text and a later one took a variable about that
type (`Let $x\in X$. Suppose that $f(x)=x$.` with `X` and `f` of the text), the variable
stood before its type, which the claim then bound a second time. Such a variable now comes
after the variables of the result so far; one whose condition names another variable of
the text by its place is a finding (say in the result what it is).

Built on 2026-11-30, the product of two types (step 3), again in the way of `$G/N$`:
`$X\times Y$` binds a type `P` of the class `Pairs X Y P` (two projections and a pairing)
with the hypothesis that the three make it the product (`IsProductOf`: the components of a
pair are the two objects, and every element is the pair of its components), and the
translator writes Lean's `X × Y` with `Prod.fst`, `Prod.snd` and `Prod.mk` (`prod_built`).
What differs from the quotient and the domain:

*No word binds it.* A quotient and a domain are bound by a sentence that the reading puts
before the one that writes them, which works for a letter. The factors of a product are
types of any shape (a product, a domain, the real numbers), so the product is bound by the
reader itself: before a sentence of a result is read, for every `\times` in its formulas
whose factors are types and of which one is a type of the article, and again where a
binder of the sentence has just bound the factors. A product is found again by its two
types, not by its name, so `$X\times Y$` in a later sentence is the same type and
`$(X\times Y)\times Z$` is the product of that type and `Z`. The constants are found by
their roles in a table of the vocabulary (`Vocab.constIncl`: `first`, `second`, `pair`,
`product`, beside the `inclusion` of a domain), so the reader names no constant.

*A claim keeps the types that its types are built from.* A claim is said of the variables
of the result that it uses. A product is used where no formula names it by a variable
(`there is $p\in X\times Y$`), and its hypothesis names its factors, which must be bound
before it. So a built type that the reading of a claim reaches is among the claim's
variables in the order of the result (the claim is read a second time with it, where the
first reading did not have it), and a used built type keeps the types it is built from, to
any depth. This holds for every type whose binder names other types, not for products
alone.

*Three factors.* `$X\times Y\times Z$` is not read: its elements are pairs of a pair and
an object or of an object and a pair, the components `$p_1$`, `$p_2$` differ between the
two, and the printed text does not say which is meant. With parentheses it is read. Tuples
as a type of their own (with `$p_3$`) are open.

*Quotients of any type.* The quotient was read of a letter (`$X/{\sim}$`). It is now read
of every type that the result has, written in parentheses (`$(X\times Y)/{\sim}$`), and
is named by the tokens of that type.

*Sets of numbers stay the core's.* `$[0,1]\times[0,1]$` and a function on it are read as
before (a function of two real variables): a product is a type of this kind only where one
factor is a type of the article.

Built on 2026-11-30, the two obligations of step 2.

*The relation is an equivalence relation.* A relation that the article defines is an
object (`Define a relation $\sim$ on $X$ by …`, a definition of the symbol), and the
quotient by it is read with a mark on the relation (`relOf`, the relation itself) that is
defined where the relation is an equivalence relation. So `Equivalence r` is part of
`meaningfulK` of every claim about the quotient, and the translator, which finds no
`Setoid` for the relation, takes the second theorem of the constant
(`quotientRel_built (h : Equivalence r)`) and states the claim with `h` as a hypothesis and
`Quotient ⟨r, h⟩`: an argument of a theorem of a built type that is a proposition and that
nothing gives is a hypothesis of the statement. The obligation is stated under the
variables of the result, not under its `Suppose` sentences (a claim is meaningful or not
before its hypotheses are assumed): a relation that is an equivalence relation only under
such a hypothesis has the hypothesis in a binder (`a map $f$ with …`).

*A map defined by representatives is well defined.* `Define $g\colon A\to B$ by $φ$` is
read as the claim that there is a map with the property `φ`, followed by a binder of every
such map. The claim is the obligation, in the place where the article makes it, under the
hypotheses so far, with a proof of its own (`Quotient.lift`). No description operator and
no choice is needed: what follows holds for every map with the property, which is more
than for a chosen one, and where the map is unique (on a quotient it is) it is the same.
This form is not special to quotients: it is the reading of a definition by a property.

Built on 2026-11-30, the quotient by an equivalence relation (the first part of step 2),
in the way of `$G/N$`: `$X/{\sim}$` binds a set `Q` with a surjective map whose relation
(`relKer`: two elements have the same value) is `\sim`, and the translator writes Lean's
`Quotient s` with `Quotient.mk s` where the relation is a variable for an equivalence
relation, which it states as a `Setoid` (`isEquivalence_iff`, `quotientSetoid_built`). As
with `$G/N$`, the quotient is read only by a relation that the result has bound as an
equivalence relation: by another relation no such set exists, and a statement about it
would say nothing. For a relation that the article defines this licence will be an
obligation of the article (the proof that it is an equivalence relation), which is the
next part.

Built on 2026-11-30, a set as a domain (the first part of step 1): `$f\colon A\to Y$` and
`$g\colon X\to B$` for subsets that the result has bound, stated with the subtype
([writing](writing.md), `tests/TypeSubs`). Before it such a map was read as a map of the
whole type that sends `A` into the codomain, and `injective`, `surjective`, `a
homomorphism` were said of that map on the whole type: a hypothesis that the article does
not make, so the statement was weaker than the article's. That reading is gone: where the
reading with the domain does not read a sentence, the sentence is a finding. The domain
has no structure yet (step 5), so a continuous map or a homomorphism on a subset is a
finding for now.

Three points were decided while building. The domain is bound where the result binds the
set, not where the map comes: the compiler knows from the table of the results
(`envTable`) which sets a result uses as a domain, so a letter that is bound in the set
before the map is an element of the domain too (a `Let` that binds the set and more is read
part by part for that). The class of the inclusion comes with the set and not with a letter
of a type, so the set may be one of sets (`Incl (Set X) S`). And a definition about a map on
a set is stated for every type with an inclusion that is the domain of some set
(`{S : Type} [Incl X S]`), which the claims use at the subtype.

Found on the way: a hypothesis about all elements of a set (`Suppose that $f(B)\in B$ for
all $B\in\mathcal{A}$.`) was not counted as a hypothesis about the set, so a claim about the
set that does not name `f` was stated without it (a stronger statement). It is counted now.

Built on 2026-11-30, quotients: `$G/N$` and `$R/I$` as proposed, with three points that
the proposal left open. The result binds the type from the sentence that first writes it,
for the sentences after it too. The quotient is read only by a subset that the result has
bound as a normal subgroup or an ideal, since by another subset the hypothesis on the map
cannot hold and the statement would say nothing. And the translator writes Mathlib's
quotient only by a variable for such a structure; it never takes a normal closure.

Decided on 2026-11-30: the translator's rule is accepted (1); a set with a structure is
stated as the structure (2), which is built: `tests/TypeSubs` states `∀ (H : Subgroup G)`,
`∀ (N : Subgroup G) [N.Normal]`, `∀ (I : Ideal R)` (the rule is in the
[design](structures-design.md), under the translator); the order is as proposed (3). A
vector space whose field is not named has a rigorous reading where there is one (above).

1. **The translator's rule.** Accept that a built type is stated as Mathlib's type by the
   translator, in the same trust as every statement about bound types today?
2. **The binder of the subset.** With the rule, `G ⧸ Subgroup.normalClosure N` is what a
   statement shows. It could show `G ⧸ N` for `N : Subgroup G` if the translator also
   stated a set with a structure (`N : Set G` with `∃ K : Subgroup G, K.Normal ∧ ↑K = N`)
   as the structure itself (`(N : Subgroup G) [N.Normal]`) where the set is a variable of
   the result. The two statements are equivalent by logic alone, and the second is the one
   in the first table of this page. It would change the statements of `tests/TypeSubs` too,
   to the better (`∀ (H : Subgroup G), …`), and makes the translator larger. Do it with
   this step, later, or not?
3. **The order.** Quotients of groups and rings first, then `R[x]` with the words about
   polynomials, then products and subgroups as groups.
