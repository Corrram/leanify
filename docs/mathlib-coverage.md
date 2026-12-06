# Closing the gap to Mathlib

Leanify reads a sentence only if every notion in it has a meaning in Lean. This page is the
plan for the notions that Mathlib already has and Leanify does not read yet. It was written
after five research articles by other authors were read as they are printed (November 2026),
and it is meant to be worked through in order.

One rule decides the scope. **A notion gets a field only if Mathlib backs it**: a
declaration to point at, or a definition of a few lines whose basic facts Mathlib proves.
What Mathlib does not have (the Wasserstein distance, couplings of measures on `ℝᵈ`,
elliptical laws, tangles) stays with the article: defined there in words that Leanify
reads, or named in `notions={…}` and left without a meaning.

## What the five articles showed

| Article | Sentences | Read at first | Read now | What the rest needs |
| --- | ---: | ---: | ---: | --- |
| Elbracht, Kneip, Teegen: tangles and weighted vertex sets (1811.06821) | 193 | 0 | 0 | separations as pairs of subsets of an abstract set `V`, the article's own notions with a parameter (`$k$-tangle in $G$`) |
| Pfaffelhuber: the all-heads coin game (2604.22991) | 286 | 12 | 12 (15 with its one definition rewritten by cases) | the domain of every index (`n` an integer, `p\in(0,1)`), a first value with two subscripts, limits that exist, `O(δ)` expansions |
| Coblenz, Grothe, Herrmann, Hofert: smooth bootstrap (2110.03397) | 630 | 0 | 1 | named laws (`\mathrm{Ell}_d(0,I,ψ)`), densities on `ℝᵈ`, integrals over `ℝᵈ`, equations between functions |
| Ansari, Rüschendorf: Wasserstein transport (2611.32773) | 614 | 4 | 4 | probability measures as objects, couplings, `W_2` (not in Mathlib) |
| Diestel, Elbracht, Jacobs: point sets inducing tangles (2107.01087) | 431 | 1 | 3 | as the first article; Farkas's lemma is read as printed |

What was added on the way: recursive definitions, sums over finite sets, pairs in sets of
pairs, equality in distribution, the fields `randomvectors` and `linearsystems`, square
roots of matrices, the order of vectors, `exactly one of the following holds`.

Two lessons carry the plan.

1. **A whole article is read only when its first definitions are.** In every article the
   read share stayed near zero although single statements, rewritten a little, were read.
   The count that matters is therefore not sentences but *results whose statement is read
   with every notion in it defined*. The plan measures that.
2. **Much of what failed was not a missing Mathlib notion.** Some gaps were vocabulary
   (random vectors, matrix square roots). As many were wordings of forms that are read in
   another wording, or came from how Leanify is built (a field could not use the types of
   two other fields; a notation was tied to one type in the compiler). The last kind is
   the cheapest to remove and stands in the way of every new field.

## A random sample (28 November 2026)

The five articles above were chosen near what Leanify already reads. To see the general
picture, one recent article was drawn at random from each of 25 arXiv categories of
mathematics (`math.AG` to `math.ST`) and read as printed.

| | Sentences | Read | Results | Results with a sentence read | Results read completely |
| --- | ---: | ---: | ---: | ---: | ---: |
| 24 articles (one could not be loaded) | 15241 | 118 | 1009 | 27 | 1 |

What it shows, in the order of how much it decides:

1. **The objects are structures, and the core has none.** In most of the 25 the first
   sentence of a result binds a type with structure: `Let $(M,\omega)$ be a closed symplectic
   manifold`, `Let $R$ be a graded commutative ring and $M$ a graded $R$-module`, `Let $X$
   be a locally compact space`, `Let $H$ be a complex Hilbert space`, `Let $\mathfrak F$ be a
   transitive frame`. The core language has numbers, functions and base types without
   parameters; a field encodes each structure by hand. The notation that is not read says
   the same: `\cong` (53 times), the arrows of maps between structures (`\xrightarrow`,
   `\hookrightarrow`, `\twoheadrightarrow`), `\oplus`, `\sqcup`. No step of Parts 2 to 4
   below changes this; it is a decision about the core (types with structure, objects that
   depend on other objects, maps between them), and it comes before them for a general
   article. The first part of it is built: a sentence binds a type with Mathlib's classes
   (the field `types`), a structure that the article names is a variable, and the claim is
   stated in Mathlib's words and certified
   ([Types with structure in the core](structures-design.md)). Maps between two types are
   built too (`$f\colon X\to Y$` injective, continuous, a homomorphism; `g\circ f`,
   `f(A)`, `f^{-1}(B)`). Definitions for every type and the nouns of the sample are its
   next steps.
2. **The nouns that are not read are the article's own.** `real operator system`, `bud`,
   `defect`, `persistent space`, `lighthouse`, `canonical $\Sigma$-tree`, beside the general
   `pair`, `triple`, `tuple`, `family`, `preorder`, `transitive relation`. This is step 2.2,
   for every subject.
3. **By subject, Mathlib backs about two fifths.** A judgement from the statements, not a
   check of each notion: in about 10 of the 25 the central objects are Mathlib's (relations
   and preorders, topological groups, locally compact spaces and measures, Hilbert spaces
   and C⋆-algebras, graded rings and modules, arithmetic functions, analytic functions on
   the disc, random walks, finite combinatorics, matrices and expectations); in about 6
   Mathlib has the surrounding theory and not the objects of the article; in about 7 it
   has neither (Calabi–Yau threefolds, `(∞,n)`-categories, surfaces of constant mean
   curvature, discrete integrable systems, boundary integral operators, symplectic
   topology, spectral zeta functions of polygons).

The aim is that an article is read completely after small edits by its author (`for every
integer $n\ge1$` where the article has `for $n\ge1$`; a `Throughout` sentence for its
conventions; references to its displays stay). The sample says that this aim is within reach
only for the first group of point 3, and for it only after point 1.

## The inventory of Mathlib (2 December 2026)

The plan below starts from what articles need. Its complement starts from Mathlib: every
definition, structure, class and inductive type of Mathlib's mathematical folders (58592),
sorted by whether the vocabulary means it, by its shape (a class of types, a property, a
function, an operation of a class, a type built from types) and by whether the core reads the
types of its arguments. The result is [What Mathlib has and the vocabulary does
not](mathlib-gap.md), with the ledger of the 3291 objects that can be added with the core as
it is (`mathlib-gap/ledger.tsv`), ranked by Mathlib's curated lists and by use, and the types
whose absence blocks the other 38488 (`LinearMap`, `Equiv`, `MeasureTheory.Measure`,
`Filter`, subobjects, the morphisms and functors of category theory). `python
scripts/mathlib_gap.py` writes both again.

## Part 1: what makes every later step cheap

Status (28 November 2026): 1.2, 1.3, 1.4 and 1.6 are done, 1.1 mostly, 1.5 in part.

These come first. Each is a change of the compiler or of the checks, not of the vocabulary.

| # | Step | Why | Done when |
| --- | --- | --- | --- |
| 1.1 | **Notation by method, not by type.** `\mathbb{E}[…]`, `P(…)`, `\operatorname{Var}`, `\sim`, the collective adjectives and `\lVert\cdot\rVert` are tied to one type each inside `Elab.term`. Make each a method key that any type may have (as `@of`, `@act`, `@sim`, `@identdist`, `@indep` are now), and move the special code of `randomvariables` behind those keys. | A new type (random vectors, measures, complex random variables) then gets the notation with data alone. `Elab.term` is also at the limit of what the compiler accepts in one definition. | **Mostly done:** `Elab.term` is split (`opTerm` and `probTerm` are definitions of their own, and new notation no longer breaks the build); `\mathbb{E}[X]` and `\operatorname{Cov}(X)` are the methods `@expect` and `@cov` of the type of `X`. Still to do: `P(…)`, `\operatorname{Var}` and the pointwise reading of expressions in random variables are code of `randomvariables` alone. |
| 1.2 | **Fields that build on fields, in general.** `Fields.extensions` places a field after the fields it builds on and shares their types. Let an extension build on another extension, and move every field that copies another (`majorization` on `vectors`, `matrixnorms` on `matrices`) to this mechanism. | Today two fields that both include `vectors` each bring their own vectors. Every notion that needs two types (a matrix applied to a vector, a measure of a set of vectors) needs this. | **Done:** `Fields.select` places every field after the fields it builds on (`includes`), once: `majorization`, `matrixnorms`, `markovchains`, `hilbert`, `markov`, `copulas` and the others share the words and types of their bases with every field that has them. Their own words are found from their vocabularies (`Fields.ownWords`); a new field writes them for any place (`Fields.extensions`). |
| 1.3 | **The Mathlib side is checked without the articles.** A generated Lean file that names every constant of every field with the type the vocabulary gives it (`example : Mat → Vec → Vec := Leanify.LinearSystems.mulVec`), built as its own target of `scripts/ci.sh`. | A model file is the one part that the checker does not compile. A wrong name or type shows today only when an article of that field is certified. | **Done:** `tests/ModelsCheck/Check.lean` (generated by `lake exe glossary --models`, kept up to date by `ci.sh checks`) and `bash scripts/ci.sh models`. Its first build on a machine with Mathlib is still to come. |
| 1.4 | **A notion may carry its notation.** A notion that is a description (`matrix square root of $v$`) is printed in full in every reading. Give `Notion` an optional TeX form (`{#1}^{1/2}`), as constants have. | Readings with nested square roots are several lines long, and the author has to recognise the formula. | **Done another way:** with 1.3, a notion that Mathlib has is a constant of the field with its notation (`Leanify.Matrices.sqrt`, printed `A^{1/2}`), not a description. A description stays for what has no declaration. |
| 1.5 | **Say why a sentence is prose.** With `--prose`, name for each unread sentence of a *result* the first word or formula that stopped it, and do not name a notation that was read (`\stackrel` is named today where the sentence fails for another reason). | More than 90% of the sentences of the five articles are reported as prose without a reason; the gaps of this page were found by hand. | **Partly done:** a note above a relation that is read is no longer named as unknown. An unread statement for which no notation and no noun is named now names its words that have no reading (`no reading for "trajectory", "approach"`): the words that are in no rule of the reader, in no phrase of the vocabulary and in no name that the article defines. A statement whose words are all known and whose wording is not read now names the place: the longest beginning of its first unread sentence that is a sentence of a form that is read, and the words after it (`a form reads it up to "The function $…$", and none reads it with "attains its minimum on" after that`), or that no form reads its beginning. The places named most often in two samples of articles were general wordings of statements (`Assume … and …`, `the following holds:`, `be such that`, `such that if …, then …`, a constant `depending only on …`); they are now read as the forms they stand for (`docs/writing.md`, *Other wordings of the same forms*; `tests/StatementForms`). |
| 1.6 | **A corpus and one number.** Keep the five articles (and the authors' own) as a corpus outside the tests, with a script that reports, per article, the results whose statement is read and whose notions are all defined. | The plan needs a measure that a wording trick cannot move. | **Done:** `python scripts/corpus.py --fetch` (the list is `corpus/articles.txt`; the sources are downloaded, not committed). It is run before and after every step below. |

The corpus when this page was written (`python scripts/corpus.py`):

| Article | Sentences | Read | Results | Results read completely | Notions used and not defined |
| --- | ---: | ---: | ---: | ---: | ---: |
| Elbracht, Kneip, Teegen: weighted vertex sets | 193 | 0 | 10 | 0 | 2 |
| Pfaffelhuber: the all-heads coin game | 286 | 12 | 20 | 0 | 0 |
| Coblenz, Grothe, Herrmann, Hofert: smooth bootstrap | 630 | 1 | 22 | 0 | 6 |
| Ansari, Rüschendorf: Wasserstein transport | 614 | 4 | 24 | 0 | 0 |
| Diestel, Elbracht, Jacobs: point sets inducing tangles | 431 | 3 | 14 | 1 | 2 |
| **all** | **2154** | **20** | **90** | **1** | **10** |

## Part 2: objects that an article takes for granted

The largest single gap is not a field. Both tangle articles, and most of combinatorics,
speak about **a set `V` of things that are not numbers**, its subsets, pairs of subsets,
and functions on it. The core has sets of real numbers only, and `structures` has elements
of algebraic structures.

| # | Step | Mathlib | Done when |
| --- | --- | --- | --- |
| 2.1 | **A ground set of the article.** Found when this step was begun: `Let $V$ be a finite set.` is read already, with subsets, `\lvert A\rvert`, `A\cup B`, `\sum_{v\in A}w(v)` and `w\colon V\to\mathbb{R}`, as a finite set *of real numbers* (the field `realsets`). The sentences are read; what is left is the meaning: a set of things that are not numbers needs types of the article in the core language, a decision about the core and not a gap of reading. | `Finset`, `Set.ncard`, `Finset.sum` | The lemma on maximal separations of the 2021 article (`lem:MaximalSeparations`) is read as printed once its notions are defined (2.2). |
| 2.2 | **Notions of the article with a parameter and a complement.** `a $k$-tangle in $G$`, `an orientation $\tau$ of $S$`, `$w$ induces $\tau$`: a defined noun or verb that takes a number before it and an object after `of`/`in`. | none needed | The definitions of the preliminaries of the 2021 article are read. **Partly done:** a notion of two objects with the other after a preposition, as a noun or as a phrase after its noun (`a strict divisor of $n$`, `conjugate to $h$`; [Writing](writing.md)), for numbers and for the elements of a type that the article binds. And a verb that the article defines (`We say that $x$ dominates $y$ if …`, `$g$ commutes with $h$`, without an object `$x$ fades`), said of formulas, of every, some and no object of a noun phrase, and after `that` (`tests/Verbs`). And a notion with an object before its name (`$k$-smooth`, `$h$-stable`: a letter of the result, a hyphen and the name). Still to do: an object that is a pair. |
| 2.3 | **Unordered and ordered pairs as objects.** `a separation $s=\{A,B\}$`, `its orientations $(A,B)$ and $(B,A)$`, a set of such pairs, a letter for a pair. | `Sym2`, `Prod` | `Let $s=\{A,B\}$ be a separation of $V$.` binds `s`, `A` and `B`. Done in part: a noun of the article for a tuple is a named list of binders (`A dynamical system is a pair $(X,T)$ where …`, then `Let $(Y,S)$ be a dynamical system.`; `tests/TupleNouns`). Open: one letter for the tuple, the noun said of a tuple, sets of tuples (`Prod`, `Sym2` in the core). |
| 2.4 | **Sets and families indexed by a number.** `let $\mathcal{S}_d$ denote the set of positive definite $d\times d$ matrices`, `\mathbb{S}_{++}^d`, `\mathcal{P}_2(\mathbb{R}^d)`. | n/a | **Partly done:** `For a positive integer $d$, let $\mathcal{S}_d$ denote the set of positive definite $d\times d$ matrices.` and then `$A\in\mathcal{S}_d$`. Still to do: a name with the parameter above it (`\mathbb{S}_{++}^d`), and sets of measures. |

## Part 3: fields, by what Mathlib has

Checked against the Mathlib of this repository (September 2026). "Has" means the
directory or declaration was found there; the order is by how often the five articles and
the authors' own articles need it.

| # | Field or extension | Mathlib has | Leanify has | First step |
| --- | --- | --- | --- | --- |
| 3.1 | **Probability measures as objects** (extension on `vectors`): `a probability measure $P$ on $\mathbb{R}^d$`, `$X\sim P$`, `P(A)`, `\int f\,dP`, finite second moment, the law of `X`, push-forward | `ProbabilityMeasure`, `HasLaw`, `Measure.map`, `IdentDistrib` | laws only through distribution functions | `Let $X\sim P_0$ and $Y\sim P_1$.` for measures bound before |
| 3.2 | **Named laws on `ℝᵈ`**: the multivariate normal `N(m,\Sigma)`, and a law that the article names by its parameters (`\mathcal{E}(m,\Sigma,\nu)` defined in the article as the law of `m+RAU`) | `Distributions/Gaussian/Multivariate`, `IsGaussian`; elliptical laws: no | six laws of real random variables | `X\sim N(m,\Sigma)` for a vector `m` and a positive semidefinite `\Sigma` |
| 3.3 | **Moments of random vectors**: `\mathbb{E}[X]`, `\operatorname{Cov}(X)` as a matrix, `\mathbb{E}\lVert X\rVert^2`, `\mathbb{E}[f(X)]` | integrals, `covarianceBilin` | the mean vector by words | **done** (`\mathbb{E}[AX+b]=A\,\mathbb{E}[X]+b`, `\operatorname{Cov}(X)` as a matrix); `\mathbb{E}[f(X)]` and `\mathbb{E}\lVert X\rVert^2` are still to do |
| 3.4 | **Convergence of random variables and laws**: almost surely, in probability, in distribution, `\xrightarrow{d}`; the law of large numbers and the central limit theorem as statements | `StrongLaw`, `CentralLimitTheorem`, `LevyProkhorovMetric`, `Portmanteau`, `Tight` | none | `$X_n\to X$ almost surely` for a sequence of random variables |
| 3.5 | **Conditioning**: `\mathbb{E}[X\mid Y]`, conditional laws, kernels, martingales | `ConditionalExpectation`, `Kernel`, `Martingale`, `HasCondDistrib` | `P(A\mid B)` of events | `\mathbb{E}[\mathbb{E}[X\mid Y]]=\mathbb{E}[X]` |
| 3.6 | **Measures and integrals beyond the line**: `\int_{\mathbb{R}^d}f(x)\,dx`, a density on `ℝᵈ`, absolutely continuous, Radon–Nikodym derivative, product measure, `L^p` | `MeasureTheory/Integral`, `Measure/Decomposition/RadonNikodym`, `Constructions/Pi` | integrals over intervals and the unit square | `\int_{\mathbb{R}^d}k(x)\,dx=1` for a function of vectors |
| 3.7 | **Spectral theory of symmetric matrices**: eigenspaces, their dimensions, orthogonal projections, `K=\sum_j\kappa_j\pi_j`, orthogonal matrices acting on vectors, the eigenvalues as a list | `Eigenspace`, `Matrix/Spectrum`, `InnerProductSpace/Projection` | real eigenvalues as a set, eigenvectors | `let $\kappa_1,\ldots,\kappa_k$ be the distinct eigenvalues of $K$` |
| 3.8 | **Convex analysis on `ℝᵈ`**: convex sets and cones, hulls, extreme points, convex and lower semicontinuous functions of vectors, Jensen, separation | `Analysis/Convex` (`Cone`, `Hull`, `Extreme`, `KreinMilman`, `Jensen`) | convexity of real functions and of sets of reals | `a convex function $\varphi\colon\mathbb{R}^d\to\mathbb{R}$` |
| 3.9 | **Calculus on `ℝᵈ`**: gradient, derivative of a map `ℝⁿ→ℝᵐ`, continuity and differentiability of functions of vectors, Lagrange multipliers | `Calculus/FDeriv`, `Gradient`, `LagrangeMultipliers` | derivatives of real functions, partial derivatives on the square | `\nabla f(x)=0` at a minimiser |
| 3.10 | **Orders and lattices**: a partial order of the article, maximal elements, chains, suprema, submodular functions | `Order` (128 entries), `Combinatorics/SetFamily` | the order of numbers, of vectors, stochastic orders; with the field `types`: partially and totally ordered sets, upper bounds, least upper bounds, greatest elements, monotone maps | `the maximal elements of $\tau$` after 2.1 |
| 3.11 | **Set systems and matroids**: families of subsets of a ground set, Hall's theorem, matroids | `SetFamily`, `Hall`, `Matroid` | graphs with their vertices and edges | after 2.1 |

Not on the list: category theory, algebraic geometry, representation theory. Their objects
are types and structures on types. The core language has these since November 2026
([Types with structure in the core](structures-design.md)): types that a sentence binds
with the classes of Mathlib, maps between them, and definitions of the article that hold
for every such type (`A ring $R$ is called reduced if …`, `Every boolean ring is
reduced.`). What these fields need beyond that are types built from types (`Subgroup G`,
`G →* H`, quotients) and types that depend on numbers. Modules and vector spaces over a ring
or a field of the article are read (`tests/TypeModules`), and sequences of elements of a
type with their limits (`tests/TypeSeqs`), algebras over a commutative ring or a field, and
spaces over the complex numbers (`tests/TypeComplex`). The nouns and adjectives for the kinds
of structure that Mathlib has as classes are read too (`tests/TypeKinds`): rings and fields
by a property (integral, principal ideal, Dedekind and unique factorization domains, number
fields), properties of groups and of topological spaces, topological groups and vector
spaces, normed algebras and C*-algebras, Lie algebras, lattices and measurable spaces; and a
noun said of a type that a sentence has bound (`$R$ is an integral domain`). Subgroups, normal subgroups, ideals and subrings of such a type are read as
subsets that are the sets of Mathlib's structures, with orders, indices, the centre, kernels
and units (`tests/TypeSubs`). Every class of
the vocabulary is checked against Mathlib in `tests/ModelsCheck`: that it is a class, over
the classes it is said to need, and gives the classes it is said to give.

## Part 4: wordings met more than once

Each is a form that is read in another wording today. They are small, and each was the
only reason some statement was not read.

- a definition of a notion whose condition names two new objects (`if for all independent
  random vectors $X_1$ and $X_2$ with … we have …`);
- `where $q=1-p$` and `with $w_{0,p}=1$` after a display, as a definition or a first value;
- indices given once for several objects (`For $i=0,1$, let $P_i=…$`, `$\Sigma_i$, $i=0,1$`);
- an equation between functions (`\varphi_{X+Y}=\varphi_X\cdot\varphi_Y`) as the equation at
  every point of their domain;
- `the limit $\lim_{n\to\infty}a_n$ exists`, `$n\mapsto a_n$ is strictly increasing`;
- a letter without a domain that the article fixes once (`Throughout, $n$ and $k$ are
  integers and $p\in(0,1)$.`), instead of reading it as any real number;
- macros that draw a symbol with kerns (`\lowfwd s{1.5}2` for an arrow over `s`): a
  declaration in the preamble that such a macro is the symbol `\vec{s}`;
- a noun phrase after `eigenvalues of $K$`, `orthogonal projection onto $E_j$`,
  `block-radius vector`;
- pronouns for the objects of the sentence before (`their sum`, `its inverse`).

Done (29 November 2026), each for every vocabulary: a verb that the article defines (step
2.2), in its forms after `is … by` and on `-ing`, in a clause of a longer sentence, and with
`neither … nor`, `not … or`, `not … any`; a type without a letter after `there is` (`There is
a trivial group.`, `There is no null field.`); `$φ$ implies [that] $ψ$` as a claim and
as the condition of a notion; a condition after the object of a phrase that follows the
formula (`$φ$ for every $x\in A$ with $ψ$`); the negation of a notion that the article
defines (`$x$ is not NAME`, `nonNAME`); the subject of a notion with the complement of its
noun or a signature (`A subset $A$ of $X$ is called …`, `A map $f\colon X\to Y$ is called
…`, `A set $S$ of real numbers is called …`). And one wrong reading was corrected: a word
that the article defines and that the core has as an adjective too (`A real number $x$ is
called positive if $x>5$`) was the core's adjective after `is` (`$3$ is positive` read
`0<3`); it is the article's notion wherever it is said of an object of that kind.

## Order of work

1. **Part 1, all of it.** No article reads more after it, and every later step is a
   fraction of its cost today. Step 1.3 first: it makes the Mathlib side of every later
   field safe to write.
2. **Steps 2.1 to 2.3, then 3.10.** They open combinatorics, where the two tangle articles
   stand at zero for one reason.
3. **Steps 3.1 to 3.3 and 2.4, then 3.7.** They open the statements of the transport and the
   bootstrap article up to the notions that Mathlib lacks, and the authors' own work on
   multivariate dependence.
4. **Part 4**, each wording when the corpus shows it as the last thing between a result and
   its reading.
5. **Steps 3.4 to 3.6, 3.8, 3.9, 3.11** in the order in which the corpus asks for them.

After each step: the corpus table of step 1.6, a test article of the field with its
expected output, the entry in `docs/writing.md` or the glossary, and `bash scripts/ci.sh`.
A step is not done while the number of results read in the corpus is the same as before it,
unless it is a step of Part 1.

## What will stay unread

By the rule at the top, and so that it is not tried again without a reason:

| Notion | Where it was met | Route |
| --- | --- | --- |
| Wasserstein distance, couplings of measures on `ℝᵈ`, optimal maps | Ansari, Rüschendorf | defined in the article, once 3.1 is there (`W_2^2(P,Q)` as an infimum over the random vectors with these laws) |
| elliptical and spherical laws, stable laws | Grothe et al.; Ansari, Rüschendorf | defined in the article from `\stackrel{d}{=}`, orthogonal matrices and 3.2 |
| tangles, separation systems | Elbracht et al. | defined in the article, after Part 2 |
| the Bures–Wasserstein distance | Ansari, Rüschendorf | read today as a definition by its formula |
