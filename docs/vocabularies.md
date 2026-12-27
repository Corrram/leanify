# Vocabulary internals

For authors, start with [choosing a library](libraries.md). This page explains how developers add new mathematical meanings.

An article defines its own symbols. What it does not define, such as
"probability measure on $[0,1]^2$" or "Lebesgue measure", comes from a *vocabulary*: a reviewed
list of fixed phrases, each with a closed term of the core language. The
constants of a vocabulary name their Lean meanings: declarations of Mathlib, or
definitions written for the field. A field is therefore data. It is written
once, reviewed once and shared by every article that uses it.

## The core language

`Leanify/Syntax.lean` defines the terms (`Tm`) and types (`Ty`) that
sentences compile to: real numbers, propositions, functions, base
types `Ty.base k` supplied by a vocabulary, and a small set of primitives
(`Prim`) with mathlib meanings: real powers, `min`, `max`,
derivatives within a set, integrals `\int_a^b`, sums, limits and the standard
properties of real functions. A subject's own notions are not among them: they are
constants of its field. This includes the interval `[0,1]` as a type of its own, with
its Lebesgue measure and its integral: they belong to the field `unitsquare`
([below](#an-interval-as-a-type)). `Leanify/Denote.lean` gives every term its Lean
denotation, relative to a model. Definite descriptions ("the unique $b$ with
…") denote `Classical.epsilon`, and are well defined when the description has
exactly one solution.

## A vocabulary

```lean
structure Vocab where
  types : List Codes        -- names of the base types (for readings)
  consts : List Ty          -- types of the constants `Tm.const i`
  constNames : List Codes   -- their names (for readings)
  constLean : List Codes    -- their Lean meanings: `Real.sinh`, `Leanify.Torus.smoothT2`
  typeLean : List (Codes × Codes)  -- the Lean type of each base type, and an element of it
  modules : List Codes      -- the Lean modules that define the meanings
  nouns : List Noun         -- "distribution function on $[0,1]^2$"
  mods : List Modifier      -- "Borel measurable", "with uniform marginals"
  adjectives : List Adjective  -- "convex", "compact with respect to uniform convergence"
  notions : List Notion     -- "Lebesgue measure on $[0,1]$"
  methods : List Method     -- `z+w` on the complex numbers (below)
  symbols : List Symbol     -- `\mathrm{i}`, `\mathbb{C}`, `\sinh`
  intervals : List IntervalType  -- `[0,1]` as a type of its own (below)
```

The smallest field is `hyperbolic` (`Leanify/Library/Hyperbolic.lean`), all of it:

```lean
def vocab : Vocab where
  consts := [.real ⟶ .real, .real ⟶ .real, .real ⟶ .real]
  constNames := [w!"\\sinh", w!"\\cosh", w!"\\tanh"]
  constLean := [w!"Real.sinh", w!"Real.cosh", w!"Real.tanh"]
  modules := [w!"Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"]
  symbols := [
    { sym := w!"\\sinh", ty := .real ⟶ .real, const := some 0 },
    { sym := w!"\\cosh", ty := .real ⟶ .real, const := some 1 },
    { sym := w!"\\tanh", ty := .real ⟶ .real, const := some 2 }]
```

Three symbols, their type, and the names of three Mathlib functions. With
`--vocab hyperbolic`, `$\cosh(x)^2-\sinh(x)^2=1$` and `$\cosh x\ge1$` are read, and
their Lean statements are about `Real.cosh` and `Real.sinh`. (That a named function
applies to what follows it, `\cosh x`, is syntax: it holds for LaTeX's operator names,
whatever field gives one its meaning.) Nothing else was written for the field: no
constructor of the core language, no denotation, no model.

A function of a field may have a domain. The field `trigonometry`
(`Leanify/Library/Trigonometry.lean`) gives `\arcsin`, `\arccos`, `\arctan` and
`\cot` their Mathlib meanings, and says where the article may use them:

```lean
def unitBall : Tm := predR fun x => and (le (neg (num 1)) x) (le x (num 1))

    { sym := w!"\\arcsin", ty := .real ⟶ .real, const := some 0, doms := [some unitBall] }
```

`doms` are the domains of the arguments, in order (`none`: no condition), as an
article's own definitions have them. Mathlib's `Real.arcsin` is a function on all of
`ℝ` (`Real.arcsin 2 = π/2`). With the domain, a claim about `\arcsin x` is meaningful
only if `-1 ≤ x ≤ 1`: `$\arcsin 2\le2$` is read, and its condition `-1 ≤ 2 ∧ 2 ≤ 1`
cannot be proved, so the article is not certified on a value that the mathematics does
not have.

Phrases are written with `phrase!`. Words are matched literally, any formula in
the phrase is matched token for token, and `$v$` marks the variable the phrase
binds:

```lean
def vocab : Vocab where
  consts := [Ty.sq ⟶ .prop, Ty.sq ⟶ .prop, Ty.meas2 ⟶ .prop, Ty.meas2 ⟶ .prop]
  nouns := [
    { sing := phrase!"distribution function on $[0,1]^2$",
      plural := phrase!"distribution functions on $[0,1]^2$", ty := sq, pred := .const 0 },
    { sing := phrase!"probability measure $v$ on $[0,1]^2$",
      plural := phrase!"probability measures $v$ on $[0,1]^2$", ty := meas2, pred := .const 2 }]
  mods := [
    { phrase := phrase!"with uniform marginals", prenominal := false, ty := Ty.sq, pred := .const 1 },
    { phrase := phrase!"with uniform marginals", prenominal := false, ty := Ty.meas2, pred := .const 3 }]
```

This is a part of `Leanify.UnitSquare.vocab`. With it, the sentence

> let $\mathcal{D}$ denote the class of standard distribution functions, that is,
> distribution functions on $[0,1]^2$ with uniform marginals.

defines `\mathcal{D}` as the predicate `fun F => DistFn F ∧ UnifMarg F`. The
full list of its phrases is in `Leanify/Library/UnitSquare.lean`.

Vocabularies combine with `++` (`Vocab.core ++ UnitSquare.vocab`): the base
types and constants of the second are renumbered after those of the first. An
article may name several fields with constants and types of their own
(`--vocab numbers,torus,hyperbolic,trigonometry`).

A modifier may have variables of its own, numbers that the article writes where the
phrase stands: `on $v$ vertices` (field `graphs`), `of degree $v$` (`polynomials`),
`$v$-regular`, `$v\times v$` (`matrices`). Its predicate takes their values first, then
the object:

```lean
    { phrase := phrase!"on $v$ vertices", prenominal := false, ty := G,
      pred := close <| lamR fun n => lamT G (fun _ => tt) fun g => eq (nv g) n }
```

`Let $G$ be a graph on $n$ vertices.`, `For every $k$-regular graph $G$ on $n$ vertices, …`
and `Let $A$ and $B$ be $n\times n$ matrices.` are then read; the formulas of the
modifier are terms in the scope of the sentence (`n` a variable of the result), not
variables that the noun phrase binds. A phrase may have a hyphen (`prime-counting
function`, `triangle-free`), and `$v$th` also matches `$n$-th`. `non-` and the word after it
are one word, in a phrase as in the sentence (`Lex.nonJoin`): `phrase!"non-zero-divisor"` is
`nonzero-divisor` and matches `non-zero-divisor` and `nonzero-divisor`; `phrase!"non-unital ring"`
is `nonunital ring` and matches `non-unital ring` and `nonunital ring`.

The variables of a modifier have the types of the first arguments of its predicate: a
number, or an object (`orthogonal to $v$` in `vectors` takes a vector, `isomorphic to $v$`
in `structures` a group, `lying on $v$` in `geometry` a set of points, `local minimizer of $v$`
in `optimization` a real function). A modifier is also
stated after `is` (`$x$ is orthogonal to $y$`, `$S$ is of measure zero` as `$S$ is null`,
`$x$ is a local minimizer of $f$`),
and a phrase may have a comma (`with vertices $v$, $v$ and $v$`). The methods
`fn "@norm"` and `fn "@inner"` of a type are `\lVert x\rVert` and `\langle x,y\rangle`.

The *domains* of a notion's arguments are its `doms`: a predicate of each argument, in
which the arguments before it may occur (`a < b` for the uniform density on `[a,b]`). The
same condition belongs in the notion's value, as the domain of the argument's `lamT`: a
definition made from the notion (`We write $H(x,y)$ for the harmonic mean of $x$ and
$y$.`) is then well defined on its domain, and each use asks for it. `Build.dom1`,
`dom2` and `dom3` write such a predicate for an argument that speaks about itself, about the
argument before it, or about the two before it. A notion whose value is a function may
give a domain to the argument of that function too (`the moment generating function of
$f$`, of type `F ⟶ F`, has a domain for `t`): `K_f(t)` after `We write $K_f$ for …` asks
for it.

The *parts* of a noun (`Noun.parts`) are the notions by which an article names an object
of the noun together with what it is given by: `graph` has `vertex set of $v$` and `edge
set of $v$`, so that `Let $G=(V,E)$ be a graph.` binds `G`, then `V` as the vertex set of
`G` and `E` as its edge set. Each part is the name of a notion of the field with the
object as its one variable; the letters take the parts in their order, and their number
has to be that of the parts. A new letter after the name of such a notion at the end of a
noun phrase is bound in the same way (`a graph $G$ with vertex set $V$`, `a square matrix
$A$ with determinant $d$`): this needs no `parts`, only the notion.

An *adjective* is a property of objects of one type that a sentence states with
`$X$ is ADJ [on $A$]`: the unit square's field has `convex`, `concave` and
`lower semicontinuous with respect to uniform convergence` for a quantity of
copulas on a class, and `convex` and `compact with respect to uniform
convergence` for a class. The adjectives of real numbers, real functions and
sets of points of the plane belong to the core.

## Notation on a vocabulary's types

As in Python, where `+` calls the `__add__` of its operands' class, notation means
what the type of its operands says. The core reads `+`, `-`, products, `/`, powers,
`\lvert\cdot\rvert`, `\le`, `<` and finite sums of real numbers. A vocabulary that
declares a type of its own says what that notation means on it, by *methods*: each
method names a piece of notation (`OpKey`) and the constant it is on that type.

```lean
structure Method where
  ty : Ty          -- the type (a base type of the vocabulary)
  op : OpKey       -- ofReal, add, sub, mul, div, neg, pow, abs, sum, prod, le, lt,
                   -- fn "\exp" (a named function), decor "\overline" (a decoration),
                   -- decor "^\top" (a superscript: `A^\top`, `A^T`), call (`\sigma(i)`)
  const : Nat      -- the constant that is this notation on the type
  dom : Option Tm  -- where it is defined, if not everywhere: a predicate of its arguments
```

`ofReal` makes a real number an element of the type where one is expected (`1+z`),
`z/w` is defined when `w` is not the image of `0`, and `z^n` when `n` is a natural
number. A method with a domain is defined only there: in the field `matrices`, `A+B` asks
that the matrices have the same size and `AB` that the columns of `A` are as many as the
rows of `B` (`dom := some (.const mulable)`); in `permutations`, `\sigma\tau` asks for
permutations of the same degree and `\sigma(i)` for a point `i` of `{1, …, n}`. A claim
that uses the notation is meaningful only where the domain holds, as for `\arcsin`. A type without `le` has no order: `z\le w` is refused with a finding. *Symbols*
name a constant (`\mathrm{i}`) or all the elements of a type (`\mathbb{C}`, as a
domain), or a function (`\sinh`). The field `complex` (`Leanify/Library/Complex.lean`,
with the definitions of `ComplexModel.lean`) is such a vocabulary: one base type,
whose Lean meaning is Mathlib's `ℂ`, and fifteen constants for its notation. So are
`graphs` (Mathlib's `SimpleGraph (Fin n)`, for some `n`), `permutations`
(`Equiv.Perm (Fin n)`) and `matrices` (`Matrix (Fin m) (Fin n) ℝ`): a type of its own
is a `Σ` type when its elements come in sizes. A
constant's name says how a reading writes it: an operator (`+`), `#` for its
argument (`\lvert #\rvert`), `#1` and `#2` for two arguments
(`\operatorname{convex}(#1)\text{ on }#2`), or nothing (a real number as a
complex one). `\#` is the number sign. The reading puts an argument in parentheses
where the signs beside its place ask for them: write `#1^{\ast}`, not
`(#1)^{\ast}`. An argument without a place stands behind the name in parentheses.
The author compares the readings with the text, so two constants whose types have a
common case (`α → α → Prop` and `α → β → Prop`) have different names, unless they are one
notion. `lake exe glossary --names` checks it: it prints every constant with signs as
arguments, and also finds an argument that the reading leaves out, or that a sign beside
it takes apart (`#1\,#1^{-1}` at a product without its parentheses), and a constant whose
power reads as another term (`\mathbb{E}T_{n}^{2}`).

## An interval as a type

In an article about copulas, `$u\in[0,1]$` is a point of the unit interval and
`$C:[0,1]^2\to\mathbb{R}$` a function of two such points, which has no values outside
the square. The field `unitsquare` says so, as data:

```lean
structure IntervalType where
  lo hi : Nat        -- the interval `[lo,hi]` as written
  ty : Ty            -- the base type that it is
  val : Nat          -- the constant `T → ℝ`: the number that a point is
  point : Nat        -- `ℝ → T`: a number of the interval as a point
  integral : Nat     -- `(T → ℝ) → ℝ`, with `integrable : (T → ℝ) → Prop`
  measurable1 measurable2 lebesgue : Nat   -- measurable sets, Lebesgue measure
```

Each part is a constant of the field with a Lean meaning that it names: the type is
Mathlib's `↥unitInterval`, `val` is `Subtype.val`, `point` is `Set.projIcc 0 1 _`, the
integral is the Bochner integral for `volume`. With the field named,

* a variable in `[0,1]` has that type, and is the number `val u` wherever a number is
  expected (`u+v`, `u\le\frac12`);
* a number used as a point (`C(\frac12,1-u)`) is `point x`, which is meaningful only
  for `0 ≤ x ≤ 1`: the condition is part of what makes the claim meaningful;
* `\int_0^1 e\,dt` is the integral over the type, meaningful when the integrand is
  integrable.

Without the field, `[0,1]` is a set of real numbers like `[0,2]`: a variable in it is
a real number with `0 ≤ x ≤ 1`, and `\int_0^1` is the core's `\int_a^b`. The readable
Lean statements of an article of the field are about `↥unitInterval`, `Subtype.val`,
`Set.projIcc` and `∫ x, …`, as Mathlib writes them (`tests/Square`).

## The meanings

`#leanify_semantics` builds the model of an article's vocabulary from the names
in it:

```lean
structure Model where
  base : Nat → Type                -- the base types
  default : (k : Nat) → base k     -- an element of each (for totalized terms)
  consts : List (Val base)         -- each constant: its type and its value
  typedClaims : Nat → Prop         -- the statements of the claims about bound types
  typedDefs : Nat → Prop           -- and of the definitions about them
```

The last two are empty for a vocabulary. `#leanify_semantics` fills them, for an article
that binds types (`Let $G$ be a group`, the field `types`), with the statements that the
translator writes ([Types with structure in the core](structures-design.md)).

A field may also have entries written for every type that an article binds
(`Vocab.generic`, with the classes in `Vocab.tycons`): `Leanify/Library/Types.lean` is
the example. Its constants name Lean declarations with the type as an argument and the
classes they need as instance arguments (`Leanify.Types.mul : {α : Type} → [Mul α] → α → α
→ α`, or Mathlib's own `IsOpen`); `tests/ModelsCheck` checks each at that type, and each
line of the table of classes (`example {α : Type} [Group α] : Monoid α := inferInstance`).
An entry about the maps between two types has the two parameters `par 0` and `par 1`
(`Continuous : {α β : Type} → [TopologicalSpace α] → [TopologicalSpace β] → (α → β) →
Prop`); it is read between two types of an article that has a map between them, and from
one of them into a type that the field gives classes of its own (`Vocab.tyClasses`: `ℝ`
is a field and a metric space, which `tests/ModelsCheck` checks too).

A class may be over another type of the article (`Module K V`: `TyCon.args := [par 1]`,
with `argNeeds` for the classes of that type); the entries between the two types have both
parameters, and those about maps between two such types a third (`IsLinearMap K T`).

An article adds entries of this kind itself: a definition about a type that it binds (`A
ring $R$ is called reduced if …`, a notion of two elements of a group) is a word for every
type with the same structures. Its entry is written with the definition at the parameter
(`Tm.globAt i [(n, par 0)]`), and the classes that the definition is stated with are in
`Vocab.globNeeds`, as `Vocab.constNeeds` has those of a constant.

The article's Lean file imports the modules the vocabulary names (`leanify init`
writes the imports), and the kernel checks that every named declaration has the
type the vocabulary gives its constant. A meaning that is an `abbrev` is written
out in the readable statements (`z + w`, not `add z w`).

For the unit square, `Leanify/Library/UnitSquareModel.lean` says what the
constants mean in mathlib terms:

```lean
def distFn2 (F : I → I → ℝ) : Prop :=
  ∃ μ : Measure (I × I), IsProbabilityMeasure μ ∧
    ∀ u v : I, F u v = (μ (Set.Iic u ×ˢ Set.Iic v)).toReal

def dfUniformMarginals (F : I → I → ℝ) : Prop :=
  (∀ u : I, F u 1 = u) ∧ ∀ v : I, F 1 v = v
```

The same file proves what the proofs of an article need about these meanings, so that
an article does not prove them again: a distribution function is measurable and takes
values in `[0,1]` (`distFn2_measurable`, `distFn2_bounds`), its measure is a probability
measure (`measureOf_prob`), with uniform marginals a function of one coordinate has the
integral of the function (`integral_fst`, `integral_snd`, `integrable_fst`,
`integrable_snd`), a bounded measurable expression is integrable
(`integrable_of_bounded`, `integrableAgainst_of_bounded`), the law of a sample is a
probability measure (`sampleLaw_prob`), a larger event has a larger probability
(`sampleProbability_mono`), and `u v` is a distribution function with uniform marginals
and a bounded density (`distFn2_mul`, `dfUniformMarginals_mul`, `hasBoundedDensity_mul`:
an example for the hypotheses of a statement). With uniform marginals a distribution
function is increasing, Lipschitz and continuous (`distFn2_mono_fst`,
`distFn2_abs_sub_le`, `distFn2_continuous`: a supremum over the square is a maximum), the
coordinates of a sample are independent and uniform (`sampleLaw_map_fst`,
`sampleLaw_map_snd`), and a kernel of them has an expectation, as has the product of a
kernel of each (`isKernel_sampleIntegrable`, `isKernel_sampleIntegrable_mul`). A kernel is
a function of a sequence that is measurable and square-integrable for independent uniform
terms (`uniformLaw`). `definedness` uses some of them by itself
(`leanify_facts`, see the [reference](reference.md)).

Reviewing a vocabulary means checking that each phrase means what its Lean
meaning says. That review is the only place where words acquire meaning.
Everything an article adds is defined in the article and checked.

## Using a vocabulary

```lean
-- Compiled.lean
#leanify_article Foo "article.tex" "fnv1a64:…" with MyVocab.vocab
-- Article.lean
import MyProject.VocabMeanings
#leanify_semantics Foo "article.tex"
```

A vocabulary whose constants do not name their meanings needs a model written
by hand: `#leanify_semantics Foo "article.tex" with MyVocab.model`.

The native checker knows the vocabularies it was built with
(`lake exe leanify check article.tex --vocab unitsquare`). A project with its
own vocabulary adds a small executable:

```lean
import Leanify.Check
import MyProject.Vocab

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: check ARTICLE.tex"; pure 2
  let failed ← Leanify.checkArticle (Leanify.Vocab.core ++ MyProject.vocab) path false true
  pure (if failed == 0 then 0 else 1)
```

## Adding to the core

The core vocabulary (`Leanify/Library/Core.lean`) has the words every article may
use: *real number*, *integer*, *positive integer*, *rational number*, and the signs
*positive*, *negative*, *nonnegative*, *nonzero*. A phrase belongs there when it is
standard across subjects and has one established mathlib meaning. The notions of one subject (measures on the
unit square, functions on the torus, …) are a field, in `Leanify/Library/` or in
the project that uses them: a field needs no change of the core. A new primitive
in `Prim` needs its denotation, its definedness condition and its readable Lean
form (`Leanify/Readable.lean`), and is for what the grammar itself builds
(limits, sums, integrals), not for the words of a subject.
