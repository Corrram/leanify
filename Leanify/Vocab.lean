import Leanify.Math
import Leanify.Syntax

/-! # Vocabularies

A vocabulary supplies the meanings that an article does not define itself:
base types, constants, nouns (`probability measure $\gamma$ on $[0,1]^2$`),
modifiers (`with uniform marginals`) and named notions (`Lebesgue measure on
$[0,1]$`), and intervals that are types (`[0,1]`). Each entry pairs a fixed phrase with a closed core term. The phrases
are matched literally; there is no other source of meaning.

A vocabulary is reviewed once, together with its `Model` (the Lean meaning of
its base types and constants), and shared by every article that uses it. The
core vocabulary `Vocab.core` (`Leanify.Library.Core`) has the words about numbers that
every article may use; subject vocabularies extend it (`Vocab.append`).

Notation means what the type of its operands says, as in Python, where `+` calls
the `__add__` of its operands' class: the core reads `+`, `-`, `\cdot`, `/`, `^`,
`\lvert\cdot\rvert`, `\le` and finite sums of real numbers, and a vocabulary that
declares a type of its own says what they mean on it, by its `methods` (the complex
numbers of `Leanify.Library.Complex`). -/

namespace Leanify

/-- An item of a vocabulary phrase: a lower-case word, a fixed formula (matched
token for token), or the variable that the phrase binds (`$x$`). -/
inductive PItem where
  | w (word : Codes)
  | m (toks : List MTok)
  | v
  /-- A formula with arguments (`$C^v$`): the fixed pieces between them. -/
  | f (segs : List (List MTok))
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

abbrev Phrase := List PItem

/-- A noun: a class of objects of one type. `pred` is a closed predicate on `ty`. -/
structure Noun where
  sing : Phrase
  plural : Phrase
  ty : Ty
  pred : Tm
  /-- The field of the vocabulary the noun belongs to (empty: the core). -/
  field : Codes := []
  /-- Its meaning and Mathlib counterpart, for the glossary. -/
  doc : String := ""
  /-- A complement that names another object (`subgroup of $G$`, `vector space over
  $K$`): the words that may introduce it, its type, and the relation, a closed term
  `arg → ty → Prop` (`fun G H => H ⊆ G`). Nouns with the same words whose complements have
  different types are told apart by the complement. -/
  arg : Option (List Codes × Ty × Tm) := none
  /-- For a noun of types over another type (`vector space`): the noun of that other type
  where the phrase names none, in a `Let` or in the binder that opens a sentence (`field`:
  `Let $V$ be a vector space.` is `Let $V$ be a vector space over a field.`). The space is
  then over a type of its own, bound for every such type: the statement is about every
  field, the strongest reading. Empty: the phrase must name the other type. -/
  argDefault : List Codes := []
  /-- A noun of maps meant on a domain (`homomorphism`): `pred` takes the domain first,
  `(dom → Prop) → ty → Prop`, the domain of the signature that binds the map
  (`$\varphi\colon G\to H$`). -/
  onDomain : Bool := false
  /-- With `onDomain`, the codomain of the signature too: `pred` takes the domain, the codomain
  and the map (`isomorphism`, `$\varphi\colon G\to H$`). -/
  onCodomain : Bool := false
  /-- A noun of infinite sequences (a function of the natural numbers): its variable may be
  written `(a_n)`, and `a_n` is its term at `n`. -/
  seq : Bool := false
  /-- The noun is read only with its complement (`sequence in $X$`): alone, its words may
  belong to another phrase (`a subadditive sequence`). -/
  needsArg : Bool := false
  /-- The relation of the complement takes the domain of the complement's signature first
  (a predicate of its points): `fixed point of $f$` for `f\colon[0,1]\to\mathbb{R}` is a
  point of `[0,1]`. -/
  argOnDomain : Bool := false
  /-- A second complement after the first (`square matrix over $R$ indexed by $I$`): its
  words, in order, its type, and the relation `arg2 → ty → Prop`. A noun with it is read
  only with both complements. -/
  arg2 : Option (List Codes × Ty × Tm) := none
  /-- The parts that an object of the noun is given by, in the order in which an article
  names them (`a graph $G=(V,E)$`): the names of notions of the vocabulary, each with the
  object as its one variable (`vertex set of $v$`, `edge set of $v$`). A noun without parts is
  not introduced with them. -/
  parts : List Phrase := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A modifier restricts a noun of the same type: prenominal adjectives
(`Borel measurable`) and postnominal phrases (`with uniform marginals`). -/
structure Modifier where
  phrase : Phrase
  prenominal : Bool
  ty : Ty
  pred : Tm
  field : Codes := []
  doc : String := ""
  /-- A modifier of maps meant on a domain (`injective`): as `Noun.onDomain`. -/
  onDomain : Bool := false
  /-- And on the codomain (`surjective`): as `Noun.onCodomain`. -/
  onCodomain : Bool := false
  /-- Of an adjective of types: the types of which it does not say this, each by structures that such
  a type has together. `finitely generated` of an additive monoid is not said of a module: there
  the word has another meaning, or several (`kindModFits`). -/
  notOf : List (List Nat) := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A named notion, for `NAME is denoted by $S$` and `let $S$ denote NAME`. A notion
with variables in its phrase (`Poisson distribution with mean $v$`) is a function of
them, in order; `doms` are their domains (as for an article's definitions). -/
structure Notion where
  name : Phrase
  value : Tm
  ty : Ty
  doms : List (Option Tm) := []
  field : Codes := []
  doc : String := ""
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A piece of notation that a vocabulary can give a meaning on one of its types. -/
inductive OpKey where
  /-- A real number as an element of the type, where an element is expected (`1+z`):
  `ℝ → T`. -/
  | ofReal
  /-- `x+y`, `x-y`, `xy`, `x/y`: `T → T → T` (`x/y` is defined for `y ≠ 0`, the image of `0`). -/
  | add | sub | mul | div
  /-- `-x`: `T → T`. -/
  | neg
  /-- `x^n` for a natural number `n`: `T → ℝ → T` (defined for `n ∈ ℕ`). -/
  | pow
  /-- `\lvert x\rvert`: `T → ℝ`. -/
  | abs
  /-- `\sum_{k=a}^{b}` and `\prod_{k=a}^{b}` over the integers from `a` to `b`:
  `ℝ → ℝ → (ℝ → T) → T`. -/
  | sum | prod
  /-- `x\le y`, `x<y` (`x\ge y`, `x>y` with the arguments swapped): `T → T → Prop`. -/
  | le | lt
  /-- A named function of one element (`\exp`, `\Re`, `\operatorname{Re}`): `T → U`. -/
  | fn (name : Codes)
  /-- A decoration of a variable (`\overline{z}`, `\bar z`), or a superscript that is not
  an exponent (`A^\top`, as the decoration `^\top`): `T → U`. -/
  | decor (name : Codes)
  /-- An element applied to a number (`\sigma(i)`): `T → ℝ → U`. -/
  | call
  /-- `x=y` (and `x\ne y`): `T → T → Prop`, where equality of the type is not Lean's (the
  elements of algebraic structures, where a numeral `1` is the identity of the structure it
  is compared with). Without it, `x=y` is Lean's equality. -/
  | eq
  /-- A number as an element of a set of elements of the type (`φ(1)` for `φ\colon G\to H`:
  the identity of `G`): `(T → Prop) → ℝ → T`. A map bound by a signature on such a set
  takes a number to its value at that element. -/
  | ofRealIn
  /-- `x^{-1}`, the inverse, where the type has its own (`x^{-n}` is `(x^n)^{-1}`): `T → T`.
  Without it, `x^{-1}` is `1/x`. -/
  | inv
  /-- The maps of the type between sets of elements of other types (`$\varphi\colon G\to H$`
  for structures `G` and `H`): `(D → Prop) → (C → Prop) → T → Prop`, that the map has the
  domain `G` and the codomain `H` and maps the one into the other. A signature on a set of
  `D` into a set of `C` then binds an element of `T`, which `.call` applies. -/
  | sig
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A method: the notation `op` on elements of `ty` is the constant `const`. -/
structure Method where
  ty : Ty
  op : OpKey
  const : Nat
  /-- Its meaning and Mathlib counterpart, for the glossary. -/
  doc : String := ""
  /-- Where the notation is defined, if not everywhere: a closed predicate of its arguments
  (curried, as the constant takes them), such as that two matrices have the same size. A
  claim that uses the notation is meaningful only where it holds. -/
  dom : Option Tm := none
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A symbol of the vocabulary: a constant (`\mathrm{i}`), or, without one, the set of
all elements of `ty` (`\mathbb{C}`, as a domain: `z\in\mathbb{C}`). A symbol that is a
function may have a domain (`\arcsin` on `[-1,1]`): `doms` are the domains of its
arguments, closed predicates, as for a definition of an article. The Lean function may
have values outside (`Real.arcsin` has): an article cannot use them, because an
argument outside the domain makes its claim meaningless. -/
structure Symbol where
  sym : Codes
  ty : Ty
  const : Option Nat := none
  doms : List (Option Tm) := []
  field : Codes := []
  doc : String := ""
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- An adjective of objects of one type (`convex`, `compact with respect to uniform
convergence`): `$X$ is ADJ [on $A$]`. `pred` is a closed predicate on `ty`; with
`onDomain`, it also takes the domain on which the property is meant (`on $A$`, or else
the domain of the definition of `X`): `ty → (dom → Prop) → Prop` for `ty = dom → _`. -/
structure Adjective where
  words : List Codes
  ty : Ty
  pred : Tm
  onDomain : Bool := false
  /-- With `onDomain`, the codomain of a map bound by a signature too: `pred` takes the map,
  its domain and its codomain (`surjective`). -/
  onCodomain : Bool := false
  field : Codes := []
  doc : String := ""
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- An interval of real numbers that the vocabulary makes a type of its own (`[0,1]` in
the field `unitsquare`). An article that names the field reads a variable in the
interval (`$u\in[0,1]$`) as an element of the type, a function on it
(`$C:[0,1]^2\to\mathbb{R}$`) as a function of such elements, with no values outside,
and `\int_{lo}^{hi}` as the integral over the type. Without such a field, the interval
is a set of real numbers like any other, and the integral is the core's.

Every part is a constant of the vocabulary, with a Lean meaning that it names:

* `val : T → ℝ`, the number that an element is (used wherever a number is expected);
* `point : ℝ → T`, a number of the interval as an element (it is defined only for numbers of
  the interval: the compiler adds the condition);
* `integral : (T → ℝ) → ℝ`, defined for the functions with `integrable : (T → ℝ) → Prop`;
* `measurable1 : (T → Prop) → Prop` and `measurable2 : (T → T → Prop) → Prop`, the
  measurable sets of the interval and of its square (a set function is applied to
  these only);
* `lebesgue : (T → Prop) → ℝ`, the Lebesgue measure of a measurable set. -/
structure IntervalType where
  lo : Nat
  hi : Nat
  ty : Ty
  val : Nat
  point : Nat
  integral : Nat
  integrable : Nat
  measurable1 : Nat
  measurable2 : Nat
  lebesgue : Nat
  /-- The integral of a function on the square of the type against the probability
  measure with a given distribution function (`\int_{[0,1]^2} f(u,v)\,\mathrm{d}C(u,v)`:
  the constant takes `C`, then `f`), and the condition under which it is defined. -/
  integral2 : Option Nat := none
  integrable2 : Option Nat := none
  /-- A condition on the points of the square holds for almost every point, for the measure
  of a distribution function (the constant takes `C`, then the condition). -/
  ae2 : Option Nat := none
  /-- The Markov power `C^{\ast k}` of a function on the square of the type (the constant
  takes `C`, then `k`), and the condition on `C` under which it is meaningful (`C` is a
  copula). -/
  markovPower : Option Nat := none
  markovDom : Option Tm := none
  /-- A sample: independent observations `(U_i,V_i)`, `i = 0, 1, 2, …`, each with the
  distribution function `C`, as two sequences of points of the type. The expectation
  `\mathbb{E}_C[e]` of a function of the sample and the condition under which it is
  defined; the probability `P_C(φ)` of a condition on the sample and the condition under
  which it is defined (each constant takes `C`, then the function of the two sequences). -/
  sampleExp : Option Nat := none
  sampleInt : Option Nat := none
  sampleProb : Option Nat := none
  sampleEvent : Option Nat := none
  /-- `T is a function of the first n observations`: a function of two sequences that depends
  only on their terms below `n`. -/
  firstObs : Option Nat := none
  /-- A coupling: a probability measure on the square of the type, as a set function. The
  expectation `\mathbb{E}_\gamma[e]` of a function of its two coordinates, written `X` and
  `Z`, and the condition under which it is defined (each constant takes `γ`, then the
  function of the two points). -/
  couplingExp : Option Nat := none
  couplingInt : Option Nat := none
  /-- A random pair `(Y,Z)` with a real first and a point of the type as second coordinate,
  given by its joint law (a set function on pairs): that it is a law, the expectation of a
  function of the pair and its integrability, a condition that holds almost surely, the
  distribution function of `Y`, and that `Z` is uniformly distributed on the type. -/
  pairLaw : Option Nat := none
  pairExp : Option Nat := none
  pairInt : Option Nat := none
  pairAe : Option Nat := none
  pairDf : Option Nat := none
  pairUniform : Option Nat := none
  /-- Square-integrable functions on the interval (the field `hilbert`): the class `L^2`
  (measurable, with an integrable square) and its functions with integral zero
  (`L^2_0`), the inner product `\langle f,g\rangle = ∫ f g` and the norm
  `\lVert f\rVert = (∫ f²)^{1/2}` of such functions. -/
  memL2 : Option Nat := none
  memL20 : Option Nat := none
  inner1 : Option Nat := none
  norm1 : Option Nat := none
  /-- The same for kernels, functions of a sequence of points of the interval: the inner
  product and the norm for independent uniform terms. -/
  innerSeq : Option Nat := none
  normSeq : Option Nat := none
  /-- The norm of an operator on a class of functions (`\lVert T|_{A}\rVert`: the least upper
  bound of `\lVert Tg\rVert` over the `g` of the class with `\lVert g\rVert ≤ 1`), for operators on
  functions of the interval and on kernels. -/
  opNorm1 : Option Nat := none
  opNormSeq : Option Nat := none
  /-- `T^{\otimes m}`: an operator on functions of the interval applied to the terms
  `1, …, m` of a sequence, an operator on kernels. -/
  tensor : Option Nat := none
  /-- `T^k`: the `k`-th power (iterate) of an operator on functions of the interval. -/
  opPow : Option Nat := none
  /-- `F_S`: the component of a kernel in its Hoeffding decomposition for a finite set `S` of
  positive integers, and the subspace of the components for `S`. -/
  hoeff : Option Nat := none
  hspace : Option Nat := none
  /-- A kernel depends only on the terms `1, …, m` of a sequence. -/
  dependsFirst : Option Nat := none
  /-- That a function of a sequence is a kernel (the condition of its inner product and norm). -/
  isKernel : Option Nat := none
  /-- `\sum_{S\subseteq\{1,\dots,m\}} e`: the sum over the subsets of `\{1, …, m\}` (the constant
  takes `m`, then the summand as a function of the set). -/
  subsetSum : Option Nat := none
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A class or a type constructor of the vocabulary (`Group`, `TopologicalSpace`), by its
Lean name. A class at a type (`Group G`) is what a noun asks of a type that a sentence binds
(`Let $G$ be a group`), and the type of the structures that a sentence names (`Let $\tau$ be
a topology on $X$`). -/
structure TyCon where
  /-- Its name in readings and findings (`group`). -/
  name : Codes
  /-- The Lean class or type (`Group`). -/
  lean : Codes
  /-- The classes that a structure of this class gives on the same type (`Group` gives
  `Monoid`, by their indices): notation that needs one of them is read on a type of this
  class. Lean finds the structure where the claim is stated; the table says that it will,
  and `tests/ModelsCheck` checks each line of it. -/
  gives : List Nat := []
  /-- The classes that have to be there for this one to be stated (`CompactSpace X` needs a
  topology on `X`). -/
  needs : List Nat := []
  /-- A property of the structures that are there (`CompactSpace`), not a structure. -/
  prop : Bool := false
  /-- For a structure that is also a property of a weaker structure (`Field`: a ring is a
  field, Mathlib's `IsField`): the class of that property. `$R$ is a field` is then said of
  a type that was bound as a ring, and of a quotient (`$R/I$ is a field`). -/
  asProp : Option Nat := none
  /-- The numerals that are elements of a type of this class: `[1]` (`One`), `[0]` (`Zero`),
  and `[2]` for every numeral from `2` on (`NatCast`). -/
  numerals : List Nat := []
  /-- The notation that a structure of this class is written with, in the order in which a
  sentence names the symbols for it (`Let $(G,\star)$ be a group.`: the multiplication; `a
  ring $(R,\oplus,\odot)$`: the addition, then the multiplication; `a partially ordered set
  $(P,\preceq)$`: the order). A symbol without a meaning of its own that stands there is a
  notation for it. Empty where no sentence names symbols. -/
  carried : List OpKey := []
  /-- The types that the class takes before the type it is a structure on (`NormedSpace ℝ E`:
  `[real]`). `par 1` is another type of the article (`Module K V`: the ring or field `K`
  that a module is over), named where the type is bound (`a vector space over $K$`). -/
  args : List Ty := []
  /-- The classes that such another type has to have (`Module K V` needs `K` to be a ring). -/
  argNeeds : List Nat := []
  /-- A type built from two types of the article (`Matrix I I R`): the entries about it are
  read at each pair of types that the article binds, from the second of them on. -/
  pairs : Bool := false
  doc : String := ""
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- What `Vocab.instancesFor` looks at in an entry written for every type, other than the
types at which it is read: the parameters of its types and terms (`Ty.parsInto`,
`Tm.parsInto`, each once), and the constants and definitions that its terms use at their
types (`Tm.constsAt`, `Tm.globsAt`). The vocabulary has them computed once (`Generic.info`),
so that the kernel's audit does not compute them again in every step that binds a type.

`cons` and `sig` are sets of numbers, each written as one number (the bit `c` for the number
`c`): the kernel tests such a set in a few steps, whatever its size. With them most entries that
are not read at some types are told at once. `cons` has the class and type constructors that
stand in the types and terms of the entry. `sig` has, from the bit 8 on, the classes that the
constants of the entry need; of the bits 0 to 7 it has one, the number of types that the entry is
written for (`7` for seven or more). `sig` is 0 where it is not known: for an entry of an
article, whose definitions have needs of their own. -/
structure EntryInfo where
  pars : List Nat
  consts : List (Nat × List Ty)
  globs : List (Nat × List (Nat × Ty))
  cons : Nat := 0
  sig : Nat := 0
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-! Sets of numbers as numbers: the bit `c` says whether `c` is in the set. The kernel computes
`Nat.lor`, `Nat.land`, `Nat.shiftLeft` and `Nat.shiftRight` on numerals at once. -/
namespace Bits

/-- The set `m` with the number `c`. -/
def add (m c : Nat) : Nat := Nat.lor m (Nat.shiftLeft 1 c)

/-- The set of the numbers of a list. -/
def ofList (cs : List Nat) : Nat := cs.foldl add 0

/-- Whether `c` is in the set `m`. -/
def has (m c : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m c) 1) 1

/-- Whether every number of the set `m` is in the set `k`. -/
def within (m k : Nat) : Bool := Nat.beq (Nat.land m k) m

end Bits

/-- The classes and type constructors that stand in a type, with those of the set `acc`. -/
def Ty.consInto : Nat → Ty → Nat
  | acc, .tcon c => Bits.add acc c
  | acc, .fn a b => consInto (consInto acc a) b
  | acc, .tapp f a => consInto (consInto acc f) a
  | acc, _ => acc

/-- The classes and type constructors that stand in the types of a term (those that `Tm.anyTy`
looks at), with those of the set `acc`. -/
def Tm.consInto : Nat → Tm → Nat
  | acc, .constAt _ tys => tys.foldl Ty.consInto acc
  | acc, .globAt _ σ => σ.foldl (fun a e => Ty.consInto a e.2) acc
  | acc, .inst c | acc, .numAt _ c | acc, .undef c => Ty.consInto acc c
  | acc, .app g x => consInto (consInto acc g) x
  | acc, .lam t d b => consInto (consInto (Ty.consInto acc t) d) b
  | acc, .add x y | acc, .sub x y | acc, .mul x y | acc, .div x y | acc, .eq x y | acc, .lt x y | acc, .le x y
  | acc, .and x y | acc, .or x y | acc, .imp x y | acc, .iff x y | acc, .guard x y => consInto (consInto acc x) y
  | acc, .neg x | acc, .abs x | acc, .powNat x _ | acc, .not x => consInto acc x
  | acc, .cases c v r => consInto (consInto (consInto acc c) v) r
  | acc, .all t b | acc, .ex t b | acc, .the t b => consInto (Ty.consInto acc t) b
  | acc, _ => acc

/-- The `EntryInfo` of an entry with the types `tys` and the terms `tms`. -/
def EntryInfo.of (tys : List Ty) (tms : List Tm) : EntryInfo :=
  { pars := tms.foldl Tm.parsInto (tys.foldl Ty.parsInto [])
    consts := tms.flatMap Tm.constsAt
    globs := tms.flatMap Tm.globsAt
    cons := tms.foldl Tm.consInto (tys.foldl Ty.consInto 0) }

/-- The types and terms of each kind of entry, as `Vocab.instancesFor` checks them. -/
def EntryInfo.adjective (a : Adjective) : EntryInfo := EntryInfo.of [a.ty] [a.pred]

def EntryInfo.noun (n : Noun) : EntryInfo :=
  EntryInfo.of ([n.ty] ++ (n.arg.map fun a => [a.2.1]).getD [] ++ (n.arg2.map fun a => [a.2.1]).getD [])
    ([n.pred] ++ (n.arg.map fun a => [a.2.2]).getD [] ++ (n.arg2.map fun a => [a.2.2]).getD [])

def EntryInfo.modifier (m : Modifier) : EntryInfo := EntryInfo.of [m.ty] [m.pred]

def EntryInfo.notion (n : Notion) : EntryInfo := EntryInfo.of [n.ty] ([n.value] ++ n.doms.filterMap id)

def EntryInfo.symbol (s : Symbol) : EntryInfo := EntryInfo.of [s.ty] (s.doms.filterMap id)

/-- The `EntryInfo` of each adjective, noun, modifier, notion and symbol of a `Generic`, in
their order. -/
structure GenericInfo where
  adjectives : List EntryInfo := []
  nouns : List EntryInfo := []
  mods : List EntryInfo := []
  notions : List EntryInfo := []
  symbols : List EntryInfo := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The number of types that an entry is written for: one more than the last of its parameters. -/
def EntryInfo.arity (e : EntryInfo) : Nat :=
  e.pars.foldl (fun n j => match Nat.ble n j with | true => j + 1 | false => n) 0

/-- Some of the entries written for every type (`Generic`), with their `EntryInfo`. -/
structure GenericPart where
  adjectives : List Adjective := []
  nouns : List Noun := []
  mods : List Modifier := []
  notions : List Notion := []
  methods : List Method := []
  info : GenericInfo := {}
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- `P` followed by `Q`. -/
def GenericPart.append (P Q : GenericPart) : GenericPart :=
  { adjectives := P.adjectives ++ Q.adjectives, nouns := P.nouns ++ Q.nouns, mods := P.mods ++ Q.mods
    notions := P.notions ++ Q.notions, methods := P.methods ++ Q.methods
    info :=
      { adjectives := P.info.adjectives ++ Q.info.adjectives, nouns := P.info.nouns ++ Q.info.nouns
        mods := P.info.mods ++ Q.info.mods, notions := P.info.notions ++ Q.info.notions } }

/-- The entries written for every type in the parts in which the reading looks for them: those
written for one type, for two, for three, and for four or more (without methods), and those about
each of the type constructors of two types (`TyCon.pairs`). A reading at two
types looks only at the entries written for two. -/
structure GenericParts where
  one : GenericPart := {}
  two : GenericPart := {}
  three : GenericPart := {}
  more : GenericPart := {}
  pairs : List (Nat × GenericPart) := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- Values by numbers (of constants), by the binary digits of the number. In the kernel's
audit a lookup in a list of pairs costs as many steps as the pairs before it, and a list
written as a function of each number (`(List.range n).map f`) as many as `f` costs for every
number; here a lookup costs as many steps as the number has binary digits. Each step of the
audit evaluates the vocabulary again, so the lists that it has for every constant are built
from such a tree (`toList`). -/
inductive NatTree (α : Type) where
  | leaf
  | node (here : Option α) (even odd : NatTree α)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

namespace NatTree

variable {α : Type}

/-- The tree with the value `v` at `i`, unless it has one there already (as `List.lookup` and
`List.find?` find the first pair). `fuel`, at least the number of binary digits of `i` (the
callers give `i + 1`), bounds the recursion. -/
def insert : Nat → NatTree α → Nat → α → NatTree α
  | 0, t, _, _ => t
  | fuel + 1, t, i, v =>
    match t, Nat.beq i 0, Nat.beq (Nat.mod i 2) 0 with
    | .leaf, true, _ => .node (some v) .leaf .leaf
    | .leaf, false, true => .node none (insert fuel .leaf (Nat.div i 2) v) .leaf
    | .leaf, false, false => .node none .leaf (insert fuel .leaf (Nat.div i 2) v)
    | .node none e o, true, _ => .node (some v) e o
    | .node (some x) e o, true, _ => .node (some x) e o
    | .node h e o, false, true => .node h (insert fuel e (Nat.div i 2) v) o
    | .node h e o, false, false => .node h e (insert fuel o (Nat.div i 2) v)

/-- The tree of lists with `v` before the values at `i`. -/
def push : Nat → NatTree (List α) → Nat → α → NatTree (List α)
  | 0, t, _, _ => t
  | fuel + 1, t, i, v =>
    match t, Nat.beq i 0, Nat.beq (Nat.mod i 2) 0 with
    | .leaf, true, _ => .node (some [v]) .leaf .leaf
    | .leaf, false, true => .node none (push fuel .leaf (Nat.div i 2) v) .leaf
    | .leaf, false, false => .node none .leaf (push fuel .leaf (Nat.div i 2) v)
    | .node h e o, true, _ => .node (some (v :: h.getD [])) e o
    | .node h e o, false, true => .node h (push fuel e (Nat.div i 2) v) o
    | .node h e o, false, false => .node h e (push fuel o (Nat.div i 2) v)

/-- The value at `i`. (Each step is one match of the tree and at most two tests of `i`, by
`Nat.beq` and `Nat.mod` alone, which the kernel computes on numerals: this lookup is the
most frequent step of an audit.) -/
def find? : NatTree α → Nat → Option α
  | .leaf, _ => none
  | .node h e o, i =>
    match Nat.beq i 0, Nat.beq (Nat.mod i 2) 0 with
    | true, _ => h
    | false, true => find? e (Nat.div i 2)
    | false, false => find? o (Nat.div i 2)

/-- The tree of the pairs `l`: `(ofList l).find? i = l.lookup i`. -/
def ofList (l : List (Nat × α)) : NatTree α :=
  l.foldl (fun t (e : Nat × α) => insert (e.1 + 1) t e.1 e.2) .leaf

/-- The values at `0`, …, `n - 1`, with `d` where the tree has none:
`(ofList l).toList n d = (List.range n).map fun i => ((l.find? (·.1 == i)).map (·.2)).getD d`. -/
def toList (t : NatTree α) (n : Nat) (d : α) : List α :=
  (List.range n).map fun i => (t.find? i).getD d

end NatTree

/-- The key of a word in a `PhraseTree`: its first two letters. -/
def wordKey : Codes → Nat
  | a :: b :: _ => Nat.add (Nat.mul 32 (Nat.land a 31)) (Nat.land b 31)
  | [a] => Nat.land a 31
  | [] => 0

/-- The entries of a list by the word with which their phrases begin, each with its place in
the list (`Vocab.prepare`). The reading asks at every place of a sentence which phrases of the
vocabulary begin there; with the tree the kernel's audit looks at those that begin with such a
word, and not at all of them. -/
structure PhraseTree (α : Type) where
  /-- The entries with a phrase that begins with a word, by the key of the word (`wordKey`). -/
  byWord : NatTree (List (Nat × α)) := .leaf
  /-- The entries with a phrase that begins with no word (`$C^*$-algebra`). -/
  noWord : List (Nat × α) := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

namespace PhraseTree

variable {α : Type}

/-- The keys of the words with which the phrases begin, each once; none where one of the phrases
begins with no word. -/
def keys : List Phrase → Option (List Nat)
  | [] => some []
  | (.w w :: _) :: ps => (keys ps).map fun ks => let k := wordKey w; if ks.any (Nat.beq k) then ks else k :: ks
  | _ => none

/-- The entries `xs`, whose phrases are `phrases`. -/
def of (phrases : α → List Phrase) (xs : List α) : PhraseTree α :=
  let ks := xs.zipIdx.map fun e => (e.2, e.1, keys (phrases e.1))
  { byWord := ks.reverse.foldl (fun t (i, x, k) => (k.getD []).foldl (fun t k => t.push (k + 1) k (i, x)) t) .leaf
    noWord := ks.filterMap fun (i, x, k) => if k.isNone then some (i, x) else none }

/-- The entries of two lists, in the order of their places. (The fuel is the sum of the lengths.) -/
def merge : Nat → List (Nat × α) → List (Nat × α) → List α
  | 0, _, _ => []
  | _ + 1, [], ys => ys.map (·.2)
  | _ + 1, xs, [] => xs.map (·.2)
  | f + 1, (i, x) :: xs, (j, y) :: ys =>
    match Nat.ble i j with
    | true => x :: merge f xs ((j, y) :: ys)
    | false => y :: merge f ((i, x) :: xs) ys

/-- The entries that may have a phrase that begins with the word `w`, in their order. -/
def beginning (t : PhraseTree α) (w : Codes) : List α :=
  let xs := (t.byWord.find? (wordKey w)).getD []
  merge (xs.length + t.noWord.length + 1) xs t.noWord

end PhraseTree

/-- What the reading asks of the phrases of the entries written for every type, computed once
(`Vocab.prepare`). The entries that an article adds (`Generic.append`) are in the lists `more…`,
after the others. -/
structure GenericPhrases where
  kinds : PhraseTree Noun := {}
  kindMods : PhraseTree Modifier := {}
  nouns : PhraseTree Noun := {}
  mods : PhraseTree Modifier := {}
  moreKinds : List Noun := []
  moreKindMods : List Modifier := []
  moreNouns : List Noun := []
  moreMods : List Modifier := []
  /-- The words before the complements of `Generic.kinds` and of `Generic.nouns`, each once, and the
  last words before the second complements of `Generic.nouns`. -/
  kindPreps : List Codes := []
  nounPreps : List Codes := []
  nounLasts : List Codes := []
  /-- The modifiers of `Generic.kindMods` and of `Generic.mods` with a variable. -/
  kindSlots : List Modifier := []
  slots : List Modifier := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The entries of a vocabulary that are written for every type: their types have the
parameter `par 0` where a type that a sentence binds is put. When a sentence binds a type
(`Let $G$ be a group`), the entries whose constants find their classes on it are read with
it, as entries of that type. -/
structure Generic where
  /-- Nouns whose objects are types (`group`, `topological space`): `ty` is `kind 0`, and
  `pred` says which classes the noun asks of the type, as a predicate of the variable that
  is the type (`fun G : kind 0 => inst (Group (par 0))`). -/
  kinds : List Noun := []
  /-- Their modifiers (`abelian`, `compact`, `Hausdorff`), in the same form. -/
  kindMods : List Modifier := []
  adjectives : List Adjective := []
  nouns : List Noun := []
  mods : List Modifier := []
  notions : List Notion := []
  methods : List Method := []
  symbols : List Symbol := []
  /-- The `EntryInfo` of the entries, where it is computed (`Vocab.prepare`); `none`: it is
  computed where it is needed (`Generic.infoOf`). -/
  info : Option GenericInfo := none
  /-- The entries in parts, where they are computed (`Vocab.prepare`). Every function that makes
  other entries of these leaves them out or computes them again. -/
  parts : Option GenericParts := none
  /-- The entries by the words of their phrases, where they are computed (`Vocab.prepare`), as
  `parts`. -/
  phrases : Option GenericPhrases := none
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

namespace Generic

/-- The words before the complements of nouns, each once. -/
def prepsOf (ns : List Noun) : List Codes := (ns.flatMap fun n => (n.arg.map (·.1)).getD []).eraseDups

/-- The last words before the second complements of nouns. -/
def lastsOf (ns : List Noun) : List Codes := ns.filterMap fun n => n.arg2.bind (·.1.getLast?)

/-- The modifiers with a variable (`on $v$ vertices`). -/
def slotsOf (ms : List Modifier) : List Modifier :=
  ms.filter fun m => m.phrase.any fun i => match i with | .v | .f _ => true | _ => false

/-- The entries of `G` by the words of their phrases. -/
def computePhrases (G : Generic) : GenericPhrases :=
  { kinds := .of (fun n => [n.sing, n.plural]) G.kinds, kindMods := .of (fun m => [m.phrase]) G.kindMods
    nouns := .of (fun n => [n.sing, n.plural]) G.nouns, mods := .of (fun m => [m.phrase]) G.mods
    kindPreps := prepsOf G.kinds, nounPreps := prepsOf G.nouns, nounLasts := lastsOf G.nouns
    kindSlots := slotsOf G.kindMods, slots := slotsOf G.mods }

/-- `prepsOf G.kinds`. -/
def kindPreps (G : Generic) : List Codes :=
  match G.phrases with | some P => P.kindPreps | none => prepsOf G.kinds

/-- `prepsOf G.nouns`. -/
def nounPreps (G : Generic) : List Codes :=
  match G.phrases with | some P => P.nounPreps | none => prepsOf G.nouns

/-- `lastsOf G.nouns`. -/
def nounLasts (G : Generic) : List Codes :=
  match G.phrases with | some P => P.nounLasts | none => lastsOf G.nouns

/-- `slotsOf G.kindMods`. -/
def kindSlots (G : Generic) : List Modifier :=
  match G.phrases with | some P => P.kindSlots | none => slotsOf G.kindMods

/-- `slotsOf G.mods`. -/
def slots (G : Generic) : List Modifier :=
  match G.phrases with | some P => P.slots | none => slotsOf G.mods

/-- The entries of `P` with those of `H` after them. -/
def morePhrases (P : GenericPhrases) (H : Generic) : GenericPhrases :=
  { P with
    moreKinds := P.moreKinds ++ H.kinds, moreKindMods := P.moreKindMods ++ H.kindMods
    moreNouns := P.moreNouns ++ H.nouns, moreMods := P.moreMods ++ H.mods
    kindPreps := P.kindPreps ++ prepsOf H.kinds, nounPreps := P.nounPreps ++ prepsOf H.nouns
    nounLasts := P.nounLasts ++ lastsOf H.nouns
    kindSlots := P.kindSlots ++ slotsOf H.kindMods, slots := P.slots ++ slotsOf H.mods }

/-- The `EntryInfo` of the entries of `G`. -/
def computeInfo (G : Generic) : GenericInfo :=
  { adjectives := G.adjectives.map EntryInfo.adjective, nouns := G.nouns.map EntryInfo.noun
    mods := G.mods.map EntryInfo.modifier, notions := G.notions.map EntryInfo.notion
    symbols := G.symbols.map EntryInfo.symbol }

/-- The `EntryInfo` of the entries of `G`: the one it has, else computed. -/
def infoOf (G : Generic) : GenericInfo := G.info.getD G.computeInfo

/-- The entries with their types changed by `ty`, their terms by `tm` and the indices of
their constants by `fc`. -/
def map (ty : Ty → Ty) (tm : Tm → Tm) (fc : Nat → Nat) (G : Generic) : Generic :=
  let noun (n : Noun) : Noun :=
    { n with ty := ty n.ty, pred := tm n.pred, arg := n.arg.map fun (ws, t, r) => (ws, ty t, tm r),
             arg2 := n.arg2.map fun (ws, t, r) => (ws, ty t, tm r) }
  let mod (m : Modifier) : Modifier := { m with ty := ty m.ty, pred := tm m.pred }
  { kinds := G.kinds.map noun
    kindMods := G.kindMods.map mod
    adjectives := G.adjectives.map fun a => { a with ty := ty a.ty, pred := tm a.pred }
    nouns := G.nouns.map noun
    mods := G.mods.map mod
    notions := G.notions.map fun n => { n with ty := ty n.ty, value := tm n.value, doms := n.doms.map (·.map tm) }
    methods := G.methods.map fun m => { m with ty := ty m.ty, const := fc m.const, dom := m.dom.map tm }
    symbols := G.symbols.map fun s => { s with ty := ty s.ty, const := s.const.map fc, doms := s.doms.map (·.map tm) } }

/-- The entries of `G`, whose `EntryInfo` is `I`, that the tests keep. -/
def keepWith (G : Generic) (I : GenericInfo) (fa : Adjective × EntryInfo → Bool) (fn : Noun × EntryInfo → Bool)
    (fm : Modifier × EntryInfo → Bool) (fo : Notion × EntryInfo → Bool) (fme : Method → Bool) : GenericPart :=
  let adjectives := (G.adjectives.zip I.adjectives).filter fa
  let nouns := (G.nouns.zip I.nouns).filter fn
  let mods := (G.mods.zip I.mods).filter fm
  let notions := (G.notions.zip I.notions).filter fo
  { adjectives := adjectives.map (·.1), nouns := nouns.map (·.1), mods := mods.map (·.1)
    notions := notions.map (·.1), methods := G.methods.filter fme
    info := { adjectives := adjectives.map (·.2), nouns := nouns.map (·.2), mods := mods.map (·.2)
              notions := notions.map (·.2) } }

/-- A part as entries of its own (without kinds and symbols). -/
def ofPart (P : GenericPart) : Generic :=
  { adjectives := P.adjectives, nouns := P.nouns, mods := P.mods, notions := P.notions, methods := P.methods
    info := some P.info }

/-- The adjectives, nouns, modifiers, notions and methods of `G` that the tests keep (no kinds
and no symbols), with their `EntryInfo` where `G` has it. `pre` says of the `EntryInfo` of an
entry that the tests can keep it: where `G` has the `EntryInfo`, the entries of which it does not
say so are not looked at. -/
def keep (G : Generic) (fa : Adjective → Bool) (fn : Noun → Bool) (fm : Modifier → Bool)
    (fo : Notion → Bool) (fme : Method → Bool) (pre : EntryInfo → Bool := fun _ => true) : Generic :=
  match G.info with
  | none =>
    { adjectives := G.adjectives.filter fa, nouns := G.nouns.filter fn, mods := G.mods.filter fm
      notions := G.notions.filter fo, methods := G.methods.filter fme }
  | some I => ofPart <| G.keepWith I (fun e => pre e.2 && fa e.1) (fun e => pre e.2 && fn e.1) (fun e => pre e.2 && fm e.1)
      (fun e => pre e.2 && fo e.1) fme

/-- The entries of `G` about a type built from two types by the constructor `c` (`TyCon.pairs`). -/
def about (G : Generic) (c : Nat) : Generic :=
  let rec men : Ty → Bool
    | .tcon k => k == c
    | .tapp f a => men f || men a
    | .fn a b => men a || men b
    | _ => false
  G.keep (fun a => men a.ty) (fun n => men n.ty) (fun m => men m.ty || m.pred.anyTy men)
    (fun n => men n.ty) (fun m => men m.ty) (fun e => Bits.has e.cons c)

private def directPairs (H : Generic) (cs : List Nat) : List (Nat × GenericPart) :=
  cs.map fun c =>
      let P := H.about c
      (c, { adjectives := P.adjectives, nouns := P.nouns, mods := P.mods, notions := P.notions
            methods := P.methods, info := P.infoOf })

-- Generic.about already requires this bit for every entry with EntryInfo.
-- Methods have no such index and must reach every leaf.
private def candidates (g : Generic) (cs : List Nat) : Generic :=
  let mask := Bits.ofList cs
  let hit (i : EntryInfo) := !Nat.beq (Nat.land i.cons mask) 0
  ofPart <| g.keepWith g.infoOf (hit ·.2) (hit ·.2) (hit ·.2) (hit ·.2) (fun _ => true)

-- Splitting only narrows the search. At any depth the leaves still use about.
private def groupedPairs (g : Generic) (cs : List Nat) (fuel : Nat) : List (Nat × GenericPart) :=
  match fuel with
  | 0 => directPairs g cs
  | n+1 =>
    if cs.length ≤ 8 then directPairs g cs else
    let (l, r) := cs.splitAt (cs.length / 2)
    groupedPairs (candidates g l) l n ++ groupedPairs (candidates g r) r n

/-- The entries of `G` in parts (`GenericParts`), with those about each of the constructors `cs`. -/
def partsOf (G : Generic) (cs : List Nat) : GenericParts :=
  let I := G.infoOf
  let at_ (p : Nat → Bool) : GenericPart :=
    G.keepWith I (p ·.2.arity) (p ·.2.arity) (p ·.2.arity) (p ·.2.arity) fun _ => false
  let H := { G with info := some I }
  { one := at_ (Nat.beq · 1), two := at_ (Nat.beq · 2), three := at_ (Nat.beq · 3), more := at_ (Nat.ble 4 ·)
    pairs := groupedPairs H cs 12 }

/-- The entries of `G` about types built by the constructors `cs`. -/
def aboutAny (G : Generic) (cs : List Nat) : Generic :=
  -- Build the mask once per map, outside the per-entry predicate.
  let mask := Bits.ofList cs
  let rec men : Ty → Bool
    | .tcon c => Bits.has mask c
    | .tapp f a => men f || men a
    | .fn a b => men a || men b
    | _ => false
  G.keep (fun a => men a.ty) (fun n => men n.ty) (fun m => men m.ty || m.pred.anyTy men)
    (fun n => men n.ty) (fun m => men m.ty) (fun e => !Nat.beq (Nat.land e.cons mask) 0)

/-- The entries of `G` about types built by the constructor `c`, from its parts where it has them. -/
def pairPart (G : Generic) (c : Nat) : Generic :=
  match G.parts.bind fun P => P.pairs.lookup c with
  | some P => ofPart P
  | none => G.about c

/-- The entries of `G` among which those written for `n` types are (`n` at least 1), with their
`EntryInfo`; without methods. -/
def forTypes (G : Generic) (n : Nat) : GenericPart :=
  match G.parts, n with
  | some P, 1 => P.one
  | some P, 2 => P.two
  | some P, 3 => P.three
  | some P, _ + 4 => P.more
  | _, _ => { adjectives := G.adjectives, nouns := G.nouns, mods := G.mods, notions := G.notions, info := G.infoOf }

/-- `G` followed by `H`. Where `G` has its `EntryInfo` or its parts, so does the result: those of
`H` are computed (an article's own entries for every type, after the vocabulary's). -/
def append (G H : Generic) : Generic :=
  { kinds := G.kinds ++ H.kinds, kindMods := G.kindMods ++ H.kindMods
    adjectives := G.adjectives ++ H.adjectives, nouns := G.nouns ++ H.nouns, mods := G.mods ++ H.mods
    notions := G.notions ++ H.notions, methods := G.methods ++ H.methods, symbols := G.symbols ++ H.symbols
    info := G.info.map fun I => let J := H.infoOf
      { adjectives := I.adjectives ++ J.adjectives, nouns := I.nouns ++ J.nouns, mods := I.mods ++ J.mods
        notions := I.notions ++ J.notions, symbols := I.symbols ++ J.symbols }
    parts := G.parts.map fun P =>
      let Q := H.partsOf (P.pairs.map (·.1))
      { one := P.one.append Q.one, two := P.two.append Q.two, three := P.three.append Q.three
        more := P.more.append Q.more
        pairs := (P.pairs.zip Q.pairs).map fun (p, q) => (p.1, p.2.append q.2) }
    phrases := G.phrases.map (morePhrases · H) }

/-- The entries of `G` with an `EntryInfo` changed by `f`. -/
def mapInfo (f : EntryInfo → EntryInfo) (I : GenericInfo) : GenericInfo :=
  { adjectives := I.adjectives.map f, nouns := I.nouns.map f, mods := I.mods.map f
    notions := I.notions.map f, symbols := I.symbols.map f }

/-- The entries that `H` has after those of `G`, where `H` is `G` with more entries
(`H = G.append (G.entriesAfter H)`). -/
def entriesAfter (G H : Generic) : Generic :=
  { kinds := H.kinds.drop G.kinds.length, kindMods := H.kindMods.drop G.kindMods.length
    adjectives := H.adjectives.drop G.adjectives.length, nouns := H.nouns.drop G.nouns.length
    mods := H.mods.drop G.mods.length, notions := H.notions.drop G.notions.length
    methods := H.methods.drop G.methods.length, symbols := H.symbols.drop G.symbols.length }

end Generic

/-- The classes that the constants of a vocabulary need (`Vocab.constNeeds`), by the binary
digits of the constant's number: the lookup that `Vocab.instancesFor` makes for every constant
of every entry that it reads at a type. -/
abbrev NeedsTree := NatTree (List Ty)

/-- What the reading looks up in the lists of a vocabulary that have a value for every class or
every constant, computed once (`Vocab.prepare`): the kernel walks a list from its first value
at every lookup, and these lists have thousands. `Vocab.tycon?`, `Vocab.const?`, `Vocab.needs`,
`Vocab.role?` and `Vocab.roles` read it. What is not in it is looked up in the lists (a
constant that an article declares after the vocabulary was prepared). -/
structure VocabIndex where
  /-- The classes and type constructors (`Vocab.tycons`), by their numbers. -/
  tycons : NatTree TyCon := .leaf
  /-- The types of the constants (`Vocab.consts`), by their numbers. -/
  consts : NatTree Ty := .leaf
  /-- The constants with a role (`Vocab.constIncl`), in their order, each after its role. -/
  roles : List (Codes × Nat) := []
  /-- The classes that have numerals (`TyCon.numerals`), in their order, each after these. -/
  numerals : List (List Nat × Nat) := []
  /-- The type constructors of two types (`TyCon.pairs`), in their order. -/
  pairs : List (TyCon × Nat) := []
  /-- The classes that are properties (`TyCon.prop`), as a set (`Bits`). -/
  props : Nat := 0
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Vocab where
  /-- Names of the base types (for readings). -/
  types : List Codes := []
  /-- Types of the constants (`Tm.const i`). -/
  consts : List Ty := []
  /-- Readable names of the constants (for readings). `#` in a name stands for the
  argument of the constant, `#1` and `#2` for its two arguments
  (`\operatorname{convex}(#1)\text{ on }#2`). An empty name shows the argument alone (a
  number as an element of a type, an element as a number); a name `\langle#\rangle…`
  shows a numeral alone; a name that begins with `\int` is written as an integral of
  the function it is applied to. -/
  constNames : List Codes := []
  /-- The Lean meaning of each constant: the name of a declaration of Mathlib or of one
  of the `modules` (`Leanify.Torus.smoothT2`, `Real.sinh`), of the type that `consts`
  gives. `#leanify_semantics` builds the model of an article's vocabulary from these
  names, so that a field is data: phrases, types and the names of their meanings. -/
  constLean : List Codes := []
  /-- For a constant that says of a subset that it has a structure (`IsSubgroup H`,
  `IsIdealOf S I`): the name of the theorem that says it in Mathlib's terms, `c H ↔ ∃ K :
  Subgroup α, ↑K = H` or `c Set.univ I ↔ ∃ J : Ideal α, J.IsPrime ∧ ↑J = I`. The translator
  states a variable with such a hypothesis as the structure itself (`Leanify.Translate`).
  Empty for the other constants. -/
  constStruct : List Codes := []
  /-- For the constant of a type built from a type (`quotKer π`, the kernel of the map of
  the quotient that `$G/N$` binds): the name of the theorem that gives Mathlib's type with
  its map, `IsGroupHom mk ∧ Function.Surjective mk ∧ quotKer mk = ↑K` for `mk : G → G ⧸ K`.
  The translator states the type that the notation binds as Mathlib's
  (`Leanify.Translate`). Empty for the other constants. -/
  constBuilt : List Codes := []
  /-- For a constant that says of a subset of the whole type what a quotient is taken by
  (`IsNormalIn Set.univ N`, `IsIdealOf Set.univ I`): its noun (`normal subgroup`). `$G/N$`
  is read where the result has bound `N` so, since the quotient by another subset is no
  group. Empty for the other constants. -/
  constQuot : List Codes := []
  /-- For a constant with which the reading builds a type from types: its role. `inclusion`:
  the inclusion of a domain into the type of its objects (`inclOf`); a set of objects that
  the article uses as a domain (`Let $f\colon A\to Y$ be a map`) is a type with this
  inclusion, and the class that the constant needs is the class of such types. `first`,
  `second`, `pair`: the two projections and the pairing of the product of two types
  (`$X\times Y$`), whose class is the one that they need; `product`: the statement that the
  three make a type the product; `domain`: that an inclusion makes a type the domain of a
  set. A structure that such a type has from the types it is built from: `induced`, said of
  a map between two types of one class, is said of the inclusion of every domain into a type
  of that class (an embedding of topological spaces, an isometry); `induced carrier` of the
  inclusion of a domain whose set a constant of the role `carrier` says to carry the
  structure (a homomorphism, of a subgroup), and of the two projections of a product;
  `product structure`, said of two projections, of those of a product (its topology).
  `tensor`: the statement that a type is the tensor product of two modules over a commutative
  ring (`$M\otimes_R N$`, at `[T, R, M, N]`), whose last class is the class of such types;
  `tmul`: the pure tensor `m ⊗ n` of two elements; `tensor map`: the tensor product `f ⊗ g` of two
  linear maps (at `[X, Y, R, M, N, M', N']`, `X` of `M` and `N`, `Y` of `M'` and `N'`).
  Empty for the other constants. -/
  constIncl : List Codes := []
  /-- The Lean meaning of each base type: the name of the type and of an element of it
  (`Complex`, `Leanify.Complex.zero`). -/
  typeLean : List (Codes × Codes) := []
  /-- The Lean modules that define the meanings (imported by the article's Lean file). -/
  modules : List Codes := []
  /-- Adjectives of the vocabulary's objects. -/
  adjectives : List Adjective := []
  nouns : List Noun := []
  mods : List Modifier := []
  notions : List Notion := []
  /-- What notation means on the vocabulary's types. -/
  methods : List Method := []
  symbols : List Symbol := []
  /-- The intervals that are types of the vocabulary. -/
  intervals : List IntervalType := []
  /-- The classes and type constructors of the vocabulary (`Ty.tcon c` is the `c`-th). -/
  tycons : List TyCon := []
  /-- The classes that a constant written for every type needs at its type parameters
  (the multiplication needs `Mul (par 0)`), by the index of the constant. It is read at a
  type that has them. -/
  constNeeds : List (Nat × List Ty) := []
  /-- The entries written for every type. -/
  generic : Generic := {}
  /-- The types at which the constant of a method is meant, for a method read at a type that
  the article binds (the multiplication of a group `G`, at `G`): the type and the notation
  of the method, and the types. -/
  methodTys : List (Ty × OpKey × List Ty) := []
  /-- The classes of the types that are not bound by the article (`ℝ` is a field and a
  metric space): an entry written for two types is read between a type that the article
  binds and such a type too (a continuous function `X → ℝ`). -/
  tyClasses : List (Ty × List Ty) := []
  /-- The classes that a definition of the article about types that it binds is stated with
  (`central`, of the elements of a group `G`: `Group G`), by the index of the definition, at
  its own types. The definition is read at the types that have them (`Tm.globAt`). -/
  globNeeds : List (Nat × List Ty) := []
  /-- `constNeeds` as a tree, where it is computed (`Vocab.prepare`); `none`: it is built where
  it is needed (`needsTree`). -/
  needsT : Option NeedsTree := none
  /-- Other lookups in the lists above, where they are computed (`Vocab.prepare`); `none`: they
  are made in the lists. -/
  index : Option VocabIndex := none
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

namespace Vocab

/-- Shift the base-type indices of a type by `k` and the indices of its classes by `kc`. -/
def shiftTy (k : Nat) (kc : Nat := 0) : Ty → Ty
  | .base i => .base (i + k)
  | .fn a b => .fn (shiftTy k kc a) (shiftTy k kc b)
  | .tcon c => .tcon (c + kc)
  | .tapp f a => .tapp (shiftTy k kc f) (shiftTy k kc a)
  | t => t

/-- The base-type indices of a type renumbered by `ft`, and the indices of its classes
shifted by `kc`. -/
def remapTy (ft : Nat → Nat) (kc : Nat := 0) : Ty → Ty
  | .base i => .base (ft i)
  | .fn a b => .fn (remapTy ft kc a) (remapTy ft kc b)
  | .tcon c => .tcon (c + kc)
  | .tapp f a => .tapp (remapTy ft kc f) (remapTy ft kc a)
  | t => t

/-- The base type of `V` that is the `i`-th base type of `W`: one with the same name and the
same Lean type (`\mathbb{C}`, `Complex`, of the fields `complex` and `types`). Two fields
that declare the same type share it. -/
def sameType (V W : Vocab) (i : Nat) : Option Nat :=
  match W.types[i]?, W.typeLean[i]? with
  | some n, some l =>
    if l.1.isEmpty then none else
    (V.types.zipIdx.find? fun (m, j) => m == n && ((V.typeLean[j]?).map (·.1)) == some l.1).map (·.2)
  | _, _ => none

/-- `V ++ W`: the entries of `W` follow those of `V`; its base types and
constants are renumbered. -/
def append (V W : Vocab) : Vocab :=
  let kt := V.types.length
  let kc := V.consts.length
  let ky := V.tycons.length
  -- (a type that both declare is one type: the entries of `W` are read at the type of `V`,
  -- and the other types of `W` follow those of `V`)
  let shared : Bool := (List.range W.types.length).any fun i => (sameType V W i).isSome
  let newIdx (i : Nat) : Nat :=
    if !shared then i + kt else
    match sameType V W i with
    | some j => j
    | none => kt + ((List.range i).filter fun k => (sameType V W k).isNone).length
  let keep {α : Type} (xs : List α) : List α :=
    if !shared then xs else (xs.zipIdx.filter fun (_, i) => (sameType V W i).isNone).map (·.1)
  let shiftTy (_ : Nat) (t : Ty) : Ty := Vocab.remapTy newIdx ky t
  let tm (t : Tm) : Tm := (t.mapTy (Vocab.remapTy newIdx ky)).shiftConst kc
  -- (a vocabulary that does not name its meanings keeps the place of its constants)
  let pad (xs : List Codes) (n : Nat) : List Codes := xs ++ List.replicate (n - xs.length) []
  { types := V.types ++ keep W.types
    consts := V.consts ++ W.consts.map (shiftTy kt)
    constNames := pad V.constNames kc ++ W.constNames
    constLean := pad V.constLean kc ++ W.constLean
    constStruct := pad V.constStruct kc ++ W.constStruct
    constBuilt := pad V.constBuilt kc ++ W.constBuilt
    constQuot := pad V.constQuot kc ++ W.constQuot
    constIncl := pad V.constIncl kc ++ W.constIncl
    typeLean := V.typeLean ++ List.replicate (kt - V.typeLean.length) ([], []) ++ keep W.typeLean
    modules := V.modules ++ W.modules.filter (!V.modules.contains ·)
    adjectives := V.adjectives ++ W.adjectives.map fun a => { a with ty := shiftTy kt a.ty, pred := tm a.pred }
    nouns := V.nouns ++ W.nouns.map fun n =>
      { n with ty := shiftTy kt n.ty, pred := tm n.pred, arg := n.arg.map fun (ws, t, r) => (ws, shiftTy kt t, tm r) }
    mods := V.mods ++ W.mods.map fun m => { m with ty := shiftTy kt m.ty, pred := tm m.pred }
    notions := V.notions ++ W.notions.map fun n =>
      { n with ty := shiftTy kt n.ty, value := tm n.value, doms := n.doms.map (·.map tm) }
    methods := V.methods ++ W.methods.map fun m =>
      { m with ty := shiftTy kt m.ty, const := m.const + kc, dom := m.dom.map tm }
    symbols := V.symbols ++ W.symbols.map fun s =>
      { s with ty := shiftTy kt s.ty, const := s.const.map (· + kc), doms := s.doms.map (·.map tm) }
    tycons := V.tycons ++ W.tycons.map fun c =>
      { c with gives := c.gives.map (· + ky), needs := c.needs.map (· + ky), asProp := c.asProp.map (· + ky) }
    constNeeds := V.constNeeds ++ W.constNeeds.map fun (i, cs) => (i + kc, cs.map (shiftTy kt))
    tyClasses := V.tyClasses ++ W.tyClasses.map fun (t, cs) => (shiftTy kt t, cs.map (shiftTy kt))
    generic := V.generic.append (W.generic.map (shiftTy kt) tm (· + kc))
    intervals := V.intervals ++ W.intervals.map fun i =>
      { i with ty := shiftTy kt i.ty, val := i.val + kc, point := i.point + kc, integral := i.integral + kc,
               integrable := i.integrable + kc, measurable1 := i.measurable1 + kc,
               measurable2 := i.measurable2 + kc, lebesgue := i.lebesgue + kc,
               integral2 := i.integral2.map (· + kc), integrable2 := i.integrable2.map (· + kc),
               ae2 := i.ae2.map (· + kc), markovPower := i.markovPower.map (· + kc),
               markovDom := i.markovDom.map tm, sampleExp := i.sampleExp.map (· + kc),
               sampleInt := i.sampleInt.map (· + kc), sampleProb := i.sampleProb.map (· + kc),
               sampleEvent := i.sampleEvent.map (· + kc), firstObs := i.firstObs.map (· + kc),
               couplingExp := i.couplingExp.map (· + kc), couplingInt := i.couplingInt.map (· + kc),
               pairLaw := i.pairLaw.map (· + kc), pairExp := i.pairExp.map (· + kc),
               pairInt := i.pairInt.map (· + kc), pairAe := i.pairAe.map (· + kc),
               pairDf := i.pairDf.map (· + kc), pairUniform := i.pairUniform.map (· + kc),
               memL2 := i.memL2.map (· + kc), memL20 := i.memL20.map (· + kc),
               inner1 := i.inner1.map (· + kc), norm1 := i.norm1.map (· + kc),
               innerSeq := i.innerSeq.map (· + kc), normSeq := i.normSeq.map (· + kc),
               opNorm1 := i.opNorm1.map (· + kc), opNormSeq := i.opNormSeq.map (· + kc),
               tensor := i.tensor.map (· + kc), opPow := i.opPow.map (· + kc), hoeff := i.hoeff.map (· + kc),
               hspace := i.hspace.map (· + kc), dependsFirst := i.dependsFirst.map (· + kc),
               isKernel := i.isKernel.map (· + kc), subsetSum := i.subsetSum.map (· + kc) } }

/-- Base-type indices of a type renumbered by `ft`. -/
def mapTy (ft : Nat → Nat) : Ty → Ty
  | .base i => .base (ft i)
  | .fn a b => .fn (mapTy ft a) (mapTy ft b)
  | .tapp f a => .tapp (mapTy ft f) (mapTy ft a)
  | t => t

/-- Base-type indices inside a term (binder annotations) renumbered by `ft`. -/
def mapTmTy (ft : Nat → Nat) (t : Tm) : Tm := t.mapTy (mapTy ft)

/-- The entries of `W` with its constants renumbered by `fc` and its types by `ft` (a field
that is placed in a vocabulary in parts: the fields it builds on, then its own words). -/
def remap (fc ft : Nat → Nat) (W : Vocab) : Vocab :=
  let tm (t : Tm) : Tm := (mapTmTy ft t).mapConst fc
  { types := W.types
    consts := W.consts.map (mapTy ft)
    constNames := W.constNames
    constLean := W.constLean
    constStruct := W.constStruct
    constBuilt := W.constBuilt
    constQuot := W.constQuot
    constIncl := W.constIncl
    typeLean := W.typeLean
    modules := W.modules
    adjectives := W.adjectives.map fun a => { a with ty := mapTy ft a.ty, pred := tm a.pred }
    nouns := W.nouns.map fun n =>
      { n with ty := mapTy ft n.ty, pred := tm n.pred, arg := n.arg.map fun (ws, t, r) => (ws, mapTy ft t, tm r) }
    mods := W.mods.map fun m => { m with ty := mapTy ft m.ty, pred := tm m.pred }
    notions := W.notions.map fun n =>
      { n with ty := mapTy ft n.ty, value := tm n.value, doms := n.doms.map (·.map tm) }
    methods := W.methods.map fun m =>
      { m with ty := mapTy ft m.ty, const := fc m.const, dom := m.dom.map tm }
    symbols := W.symbols.map fun s =>
      { s with ty := mapTy ft s.ty, const := s.const.map fc, doms := s.doms.map (·.map tm) }
    intervals := W.intervals.map fun i =>
      { i with ty := mapTy ft i.ty, val := fc i.val, point := fc i.point, integral := fc i.integral,
               integrable := fc i.integrable, measurable1 := fc i.measurable1,
               measurable2 := fc i.measurable2, lebesgue := fc i.lebesgue,
               integral2 := i.integral2.map fc, integrable2 := i.integrable2.map fc,
               ae2 := i.ae2.map fc, markovPower := i.markovPower.map fc,
               markovDom := i.markovDom.map tm, sampleExp := i.sampleExp.map fc,
               sampleInt := i.sampleInt.map fc, sampleProb := i.sampleProb.map fc,
               sampleEvent := i.sampleEvent.map fc, firstObs := i.firstObs.map fc,
               couplingExp := i.couplingExp.map fc, couplingInt := i.couplingInt.map fc,
               pairLaw := i.pairLaw.map fc, pairExp := i.pairExp.map fc,
               pairInt := i.pairInt.map fc, pairAe := i.pairAe.map fc,
               pairDf := i.pairDf.map fc, pairUniform := i.pairUniform.map fc,
               memL2 := i.memL2.map fc, memL20 := i.memL20.map fc,
               inner1 := i.inner1.map fc, norm1 := i.norm1.map fc,
               innerSeq := i.innerSeq.map fc, normSeq := i.normSeq.map fc,
               opNorm1 := i.opNorm1.map fc, opNormSeq := i.opNormSeq.map fc,
               tensor := i.tensor.map fc, opPow := i.opPow.map fc, hoeff := i.hoeff.map fc,
               hspace := i.hspace.map fc, dependsFirst := i.dependsFirst.map fc,
               isKernel := i.isKernel.map fc, subsetSum := i.subsetSum.map fc } }

instance : Append Vocab := ⟨append⟩

/-- `V` followed by the entries of `W`, where `W` is written with the indices of the
result: its constants and types come after those of `V`, and its terms may use those of `V`
(a field that builds on several fields, wherever they stand in the vocabulary). -/
def join (V W : Vocab) : Vocab :=
  let pad (xs : List Codes) (n : Nat) : List Codes := xs ++ List.replicate (n - xs.length) []
  { V with
    types := V.types ++ W.types
    consts := V.consts ++ W.consts
    constNames := pad V.constNames V.consts.length ++ W.constNames
    constLean := pad V.constLean V.consts.length ++ W.constLean
    constStruct := pad V.constStruct V.consts.length ++ W.constStruct
    constBuilt := pad V.constBuilt V.consts.length ++ W.constBuilt
    constQuot := pad V.constQuot V.consts.length ++ W.constQuot
    constIncl := pad V.constIncl V.consts.length ++ W.constIncl
    typeLean := V.typeLean ++ List.replicate (V.types.length - V.typeLean.length) ([], []) ++ W.typeLean
    modules := V.modules ++ W.modules.filter (!V.modules.contains ·)
    adjectives := V.adjectives ++ W.adjectives
    nouns := V.nouns ++ W.nouns
    mods := V.mods ++ W.mods
    notions := V.notions ++ W.notions
    methods := V.methods ++ W.methods
    symbols := V.symbols ++ W.symbols
    intervals := V.intervals ++ W.intervals
    tycons := V.tycons ++ W.tycons
    constNeeds := V.constNeeds ++ W.constNeeds
    needsT := none
    index := none
    tyClasses := V.tyClasses ++ W.tyClasses
    generic := V.generic.append W.generic }

/-- The class or type constructor `c` (`V.tycons[c]?`). -/
def tycon? (V : Vocab) (c : Nat) : Option TyCon :=
  match V.index with
  | some I => match I.tycons.find? c with
    | some t => some t
    | none => V.tycons[c]?
  | none => V.tycons[c]?

/-- The type of the constant `i` (`V.consts[i]?`). -/
def const? (V : Vocab) (i : Nat) : Option Ty :=
  match V.index with
  | some I => match I.consts.find? i with
    | some t => some t
    | none => V.consts[i]?
  | none => V.consts[i]?

/-- The classes that the constant `i` needs (`V.constNeeds`). -/
def needs (V : Vocab) (i : Nat) : List Ty :=
  match V.needsT with
  | some T => (T.find? i).getD []
  | none => (V.constNeeds.lookup i).getD []

/-- The roles of the constants in a list with one for every constant, without the empty ones. -/
def rolesOf (xs : List Codes) : List (Codes × Nat) := xs.zipIdx.filter fun e => !e.1.isEmpty

/-- The constants that have a role (`V.constIncl`), in their order, each after its role. -/
def roles (V : Vocab) : List (Codes × Nat) :=
  match V.index with
  | some I => I.roles
  | none => rolesOf V.constIncl

/-- The first constant of the role `r` (which is not empty). -/
def role? (V : Vocab) (r : Codes) : Option Nat := (V.roles.find? (·.1 == r)).map (·.2)

/-- The classes with numerals, each after these (`TyCon.numerals`). -/
def numeralsOf (ts : List TyCon) : List (List Nat × Nat) :=
  ts.zipIdx.filterMap fun (t, c) => if t.numerals.isEmpty then none else some (t.numerals, c)

/-- The classes of the vocabulary with numerals, each after these. -/
def numeralClasses (V : Vocab) : List (List Nat × Nat) :=
  match V.index with
  | some I => I.numerals
  | none => numeralsOf V.tycons

/-- The type constructors of two types (`TyCon.pairs`), with their numbers. -/
def pairCons (V : Vocab) : List (TyCon × Nat) :=
  match V.index with
  | some I => I.pairs
  | none => V.tycons.zipIdx.filter (·.1.pairs)

/-- The classes that are properties (`TyCon.prop`), as a set (`Bits`). -/
def propsOf (ts : List TyCon) : Nat :=
  ts.zipIdx.foldl (fun m e => if e.1.prop then Bits.add m e.2 else m) 0

/-- The classes of the vocabulary that are properties, as a set (`Bits`). -/
def propClasses (V : Vocab) : Nat :=
  match V.index with
  | some I => I.props
  | none => propsOf V.tycons

/-- The lookups in the lists of `V`, computed (`Vocab.prepare`). -/
def computeIndex (V : Vocab) : VocabIndex :=
  let flip {α : Type} (xs : List α) : List (Nat × α) := xs.zipIdx.map fun e => (e.2, e.1)
  { tycons := NatTree.ofList (flip V.tycons)
    consts := NatTree.ofList (flip V.consts)
    roles := rolesOf V.constIncl
    numerals := numeralsOf V.tycons
    pairs := V.tycons.zipIdx.filter (·.1.pairs)
    props := propsOf V.tycons }

/-- The class `c` at the type `t`: `Group G`, `NormedSpace ℝ E` (with the types that the
class takes before `t`). -/
def classAt (V : Vocab) (c : Nat) (t : Ty) : Ty :=
  .tapp ((((V.tycon? c).map (·.args)).getD []).foldl (fun f a => .tapp f a) (.tcon c)) t

/-- The class `need` that a class at the arguments `args` asks for, on the type of that class
(`t` where it names none): over the scalars of the class itself where it has them
(`LocallyConvexSpace ℝ E` needs `Module ℝ E`), else over the first of `scalars`. -/
def needAt (V : Vocab) (need : Nat) (args : List Ty) (t : Ty) (scalars : List Ty) : Ty :=
  let s := match args with
    | [s, _] => [s]
    | _ => scalars.take 1
  (V.classAt need (args.getLast?.getD t)).instPars ([.par 0] ++ s)

/-- The classes that a structure of the class `c` gives on its type, itself among them:
the classes its entry names, and those that they give. (Every step finds a class more, so the number of the steps, `1000`, is only a bound: the number of all
classes, which is counted anew in every call, would take half of the time of an article about types.) -/
def classesFrom (V : Vocab) (c : Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | 0, cs => cs
    | k + 1, cs =>
      let more := (cs.flatMap fun c => ((V.tycon? c).map (·.gives)).getD []).filter (!cs.contains ·)
      if more.isEmpty then cs else go k (cs ++ more.eraseDups)
  go 1000 [c]

/-- `classesFrom` as a set (`Bits`). -/
def classBits (V : Vocab) (c : Nat) : Nat := Bits.ofList (V.classesFrom c)

/-- Whether the structures `have_` (classes at types) give a structure of the class `need`
at its types. -/
def givesClass (V : Vocab) (have_ : List Ty) (need : Ty) : Bool :=
  match need.conApp with
  | some (c, args) => have_.any fun h => match h.conApp with
    -- (the structure given is on the same type, the last of the arguments, and takes the
    -- types of its own class before it: `NormedAddCommGroup E` gives `MetricSpace E`)
    | some (c', args') => Bits.has (V.classBits c') c && args'.getLast? == args.getLast? &&
      (c' == c && args' == args || c' != c && args == (((V.tycon? c).map (·.args)).getD []) ++ (args.getLast?.map ([·])).getD [] ||
        -- (a class over another type of the article gives the classes over that type that
        -- its entry names: `Algebra K A` gives `Module K A`)
        c' != c && args' == args && args.length > 1 &&
          ((V.tycon? c).map (·.args)) == ((V.tycon? c').map (·.args)))
    | none => false
  | none => false

/-- The classes that a term needs where it is stated: those of its constants written for
every type, at the types at which it uses them. -/
def needsOf (V : Vocab) (t : Tm) : List Ty :=
  (t.constsAt.flatMap fun (i, tys) => (V.needs i).map (Ty.instPars tys)) ++
  -- (and those of the article's definitions that it takes at other types)
  t.globsAt.flatMap fun (i, σ) => ((V.globNeeds.lookup i).getD []).map (Ty.substTvars σ)

/-- `constNeeds` as a tree (`NeedsTree`), for the functions that look up the constants of many
entries. -/
def needsTree (V : Vocab) : NeedsTree := V.needsT.getD (NatTree.ofList V.constNeeds)

/-- `V` with its lookups computed: the trees and lists that stand for walks through its lists
(`needsT`, `index`). -/
def withLookups (V : Vocab) : Vocab :=
  { V with needsT := some (NatTree.ofList V.constNeeds), index := some V.computeIndex }

/-- The `EntryInfo` `e` of an entry of `V` with its `sig` (an entry about a definition of an
article has none). -/
def signed (V : Vocab) (e : EntryInfo) : EntryInfo :=
  if !e.globs.isEmpty then e else
  let classes := e.consts.foldl (fun m c => (V.needs c.1).foldl (fun m t =>
    match t.conApp with | some (k, _) => Bits.add m k | none => m) m) 0
  let arity := e.arity
  { e with sig := Nat.lor (Nat.shiftLeft classes 8) (Nat.shiftLeft 1 (if arity ≤ 7 then arity else 7)) }

/-- `V` with the `EntryInfo` of its entries written for every type computed. -/
def withInfo (V : Vocab) : Vocab :=
  { V with generic := { V.generic with info := some (Generic.mapInfo V.signed V.generic.computeInfo) } }

/-- `V` with its entries written for every type in parts (`Generic.parts`) and by the words of
their phrases (`Generic.phrases`). -/
def withParts (V : Vocab) : Vocab :=
  { V with generic := { V.generic with parts := some (V.generic.partsOf (V.pairCons.map (·.2)))
                                       phrases := some V.generic.computePhrases } }

/-- `V` with what the reading of its entries written for every type at a type looks at
computed once: the lookups in its lists, the `EntryInfo` of these entries (`Generic.info`), and
the entries in parts (`Generic.parts`) and by their words (`Generic.phrases`). The kernel's audit checks the vocabulary once as a
literal, in these stages, so that it computes them once and not again in every step that binds a
type. -/
def prepare (V : Vocab) : Vocab := V.withLookups.withInfo.withParts

/-- Whether an entry can have a constant that needs the class `c` (`EntryInfo.sig`). -/
def mayNeed (c : Nat) (e : EntryInfo) : Bool := Nat.beq e.sig 0 || Bits.has e.sig (c + 8)

/-- Whether an entry can be written for four types or more (`EntryInfo.sig`). -/
def mayBeFour (e : EntryInfo) : Bool := Nat.beq e.sig 0 || !Nat.beq (Nat.land e.sig 240) 0

/-- `needsOf`, with the classes of the constants looked up in `nt`, the tree `V.needsTree`. -/
def needsIn (V : Vocab) (nt : NeedsTree) (t : Tm) : List Ty :=
  (t.constsAt.flatMap fun (i, tys) => ((nt.find? i).getD []).map (Ty.instPars tys)) ++
  t.globsAt.flatMap fun (i, σ) => ((V.globNeeds.lookup i).getD []).map (Ty.substTvars σ)

/-- Whether the class is a property (`TyCon.prop`: `Finite`, `IsDomain`), which a binder
states of a type, and not a structure that the type is bound with. -/
def isPropClass (V : Vocab) (c : Ty) : Bool :=
  match c.conApp with
  | some (j, _) => Bits.has V.propClasses j
  | none => false

/-- The properties that a term needs where it is stated (`needsOf`) and that the classes
`have_` do not give: those that the sentence must state of its types. -/
def propsMissing (V : Vocab) (have_ : List Ty) (t : Tm) : List Ty :=
  (V.needsOf t).filter fun c => V.isPropClass c && !V.givesClass have_ c

/-- The classes that the type constructors of one argument in the type need at their
argument, where that argument is one of the types `ts`, and that `fits` does not find: the
measures on `X` (`MeasureTheory.Measure X`) need a measurable space `X`, the Grothendieck
topologies on `C` a category `C`. -/
def tyNeedsMissing (V : Vocab) (ts : List Ty) (fits : Ty → Bool) : Ty → List Ty
  | .tapp f a =>
    (match f with
     | .tcon c =>
       if ts.contains a then
         ((V.tycon? c).map fun tc =>
           if tc.args.isEmpty then (tc.needs.map fun n => V.classAt n a).filter (!fits ·) else []).getD []
       else []
     | _ => []) ++ tyNeedsMissing V ts fits f ++ tyNeedsMissing V ts fits a
  | .fn a b => tyNeedsMissing V ts fits a ++ tyNeedsMissing V ts fits b
  | _ => []

/-- Entries that a vocabulary gets, in their order (`addedFor`, `withAdded`). -/
structure Added where
  adjectives : List Adjective := []
  nouns : List Noun := []
  mods : List Modifier := []
  notions : List Notion := []
  methods : List Method := []
  methodTys : List (Ty × OpKey × List Ty) := []
  symbols : List Symbol := []

/-- The entries `xs` with their `EntryInfo`, without those that one test of numbers rejects
(`EntryInfo.sig` is not in the set `allowed`): most of them, so this walks them in few steps. -/
def passing {α : Type} (allowed : Nat) : List α → List EntryInfo → List (α × EntryInfo)
  | x :: xs, e :: es =>
    match Bits.within e.sig allowed with
    | true => (x, e) :: passing allowed xs es
    | false => passing allowed xs es
  | _, _ => []

/-- The entries of `G` written for the types `ts`, read at these types, whose
structures are `cls`: each entry with as many type parameters (the last of them occurs in
it) whose constants find the classes they need, and whose types find the classes that their
constructors need (`tyNeedsMissing`). The classes and constants are those of `V`. `V` is the
vocabulary that the entries are added to, and the same for every reading of a sentence
(`withAdded`): the kernel's audit computes a lookup in `V` once, and once more for every other
vocabulary, also for one that differs from `V` in its entries alone. -/
def addedFor (V : Vocab) (G : Generic) (ts : List Ty) (cls : List Ty) : Added :=
  -- (the classes of the constants, looked up in a tree: `needsTree`)
  let nt := V.needsTree
  let cn (i : Nat) : List Ty := (nt.find? i).getD []
  let top := ts.length - 1
  -- (an entry of fewer parameters is read at each type alone, not once more with every other)
  let uses (tys : List Ty) (tms : List Tm) : Bool :=
    tys.any (Ty.hasParAt top) || tms.any (Tm.anyTy (Ty.hasParAt top))
  let it : Ty → Ty := Ty.instPars ts
  let im : Tm → Tm := Tm.instPars ts
  -- (a structure that a constant needs is one that the types were bound with; a property
  -- that it needs is stated by a binder or a hypothesis of the sentence, and is asked where
  -- the claim is made, `Elab.addClaim`)
  let fits (c : Ty) : Bool := V.givesClass cls c || V.isPropClass c
  -- (an entry is checked on its own types and terms, before they are read at `ts`: what it
  -- needs is found from its parameters and its constants, which are the same at every call,
  -- its `EntryInfo`; the vocabulary has them computed once, `Vocab.prepare`, so that the kernel
  -- does not compute them again in every step that binds a type.
  -- `ok` is `uses tys tms`, no parameter left in `tys.map it` and `tms.map im`, every class
  -- that `V.needsIn nt (im t)` names fits, and, of the entries that pass the test of the
  -- parameters, the types read at `ts` find the classes of their constructors,
  -- `tyNeedsMissing`.)
  let bad (j : Nat) : Bool := (ts.getD j (.par j)).hasPar
  -- (first what one test of numbers tells, `EntryInfo.sig`: an entry that passes is written for
  -- as many types as `ts` has, and the classes that its constants need are given by the
  -- structures `cls`, at whatever type, or are properties)
  let given : Nat := cls.foldl (fun m c => match c.conApp with
    | some (k, _) => Nat.lor m (V.classBits k)
    | none => m) V.propClasses
  let allowed : Nat := Nat.lor (Nat.shiftLeft given 8) (Nat.shiftLeft 1 (if ts.length ≤ 7 then ts.length else 7))
  -- (an entry whose constants need properties alone finds them all: a test of numbers too. They
  -- are some 500 of the entries that the test above passes, at every type)
  let props : Nat := Nat.lor (Nat.shiftLeft V.propClasses 8) 255
  let ok (tys : List Ty) (e : EntryInfo) : Bool :=
    e.pars.contains top && !e.pars.any bad &&
      tys.all (fun t => (V.tyNeedsMissing ts fits (it t)).isEmpty) &&
      (!Nat.beq e.sig 0 && Bits.within e.sig props || e.consts.all fun (i, tys) => let tys' := tys.map it; (cn i).all fun c => fits (c.instPars tys')) &&
      e.globs.all fun (i, σ) => let σ' := σ.map fun (n, u) => (n, it u)
        ((V.globNeeds.lookup i).getD []).all fun c => fits (c.substTvars σ')
  let sel {α : Type} (tys : α → List Ty) (xs : List α) (is : List EntryInfo) : List α :=
    ((passing allowed xs is).filter fun e => ok (tys e.1) e.2).map (·.1)
  let needsConst (i : Nat) : Bool :=
    (cn i).all fun c => fits (c.instPars ts)
  -- (a method is of the types of its constant and of the classes that the constant needs:
  -- the scalar multiple of a module is notation on the module, and its constant is of the
  -- module and the ring of the scalars; the dimension is of the module, over that ring)
  let okMethod (m : Method) : Bool :=
    (uses ([m.ty, (V.const? m.const).getD .prop] ++ cn m.const) (m.dom.map ([·]) |>.getD [])) &&
    !(it m.ty).hasPar && !(it ((V.const? m.const).getD .prop)).hasPar &&
    (m.dom.map ([·]) |>.getD []).all (fun t => !(im t).anyTy Ty.hasPar && (V.needsIn nt (im t)).all fits) &&
    needsConst m.const
  -- (the entries written for as many types as `ts` has are among these)
  let P := G.forTypes ts.length
  let I := P.info
  let methods := G.methods.filter okMethod
  { adjectives := (sel (fun a => [a.ty]) P.adjectives I.adjectives).map fun a =>
      { a with ty := it a.ty, pred := im a.pred }
    nouns := (sel (fun n => [n.ty] ++ (n.arg.map fun a => [a.2.1]).getD [] ++ (n.arg2.map fun a => [a.2.1]).getD [])
        P.nouns I.nouns).map fun n =>
      { n with ty := it n.ty, pred := im n.pred, arg := n.arg.map fun (ws, t, r) => (ws, it t, im r),
               arg2 := n.arg2.map fun (ws, t, r) => (ws, it t, im r) }
    mods := (sel (fun m => [m.ty]) P.mods I.mods).map fun m =>
      { m with ty := it m.ty, pred := im m.pred }
    notions := (sel (fun n => [n.ty]) P.notions I.notions).map fun n =>
      { n with ty := it n.ty, value := im n.value, doms := n.doms.map (·.map im) }
    methods := methods.map fun m => { m with ty := it m.ty, dom := m.dom.map im }
    methodTys := methods.filterMap fun m =>
      if ((V.const? m.const).map Ty.hasPar).getD false then some (it m.ty, m.op, ts) else none
    symbols := (sel (fun s => [s.ty]) G.symbols G.infoOf.symbols).map fun s =>
      { s with ty := it s.ty, doms := s.doms.map (·.map im) } }

/-- `V` with the entries `bs` after its own, those of each element of `bs` in turn. They are
put there once: in the kernel's audit each reading that was put there alone would walk the
entries of `V` and those added before it again. -/
def withAdded (V : Vocab) (bs : List Added) : Vocab :=
  { V with
    adjectives := V.adjectives ++ bs.flatMap (·.adjectives)
    nouns := V.nouns ++ bs.flatMap (·.nouns)
    mods := V.mods ++ bs.flatMap (·.mods)
    notions := V.notions ++ bs.flatMap (·.notions)
    methods := V.methods ++ bs.flatMap (·.methods)
    methodTys := V.methodTys ++ bs.flatMap (·.methodTys)
    symbols := V.symbols ++ bs.flatMap (·.symbols) }

/-- The vocabulary with its entries written for the types `ts` read at these types, whose
structures are `cls` (`addedFor`). They follow the other entries, as entries of these types. -/
def instancesFor (V : Vocab) (ts : List Ty) (cls : List Ty) : Vocab :=
  V.withAdded [V.addedFor V.generic ts cls]

/-- The entries about types built from two types (`TyCon.pairs`), read at the pairs of the
type `n` that a sentence binds with each type bound before it (`classes`: of every type).
A pair is read only where its second type has the classes that a constructor asks of its
argument (`TyCon.argNeeds`: the index type of a matrix is a finite type), so that the
vocabulary does not grow with every pair of types of an article. Each constructor's entries
are read at the pairs that fit it, not at the pairs that fit another (a disjoint union `X ⊕ Y`
asks nothing of its types, a matrix a finite index type). -/
def pairsAt (V : Vocab) (classes : List (List Ty)) (n : Nat) : List Added :=
  let ps := V.pairCons
  if ps.isEmpty then [] else
  let G := V.generic
  let has (k c : Nat) : Bool := (classes.getD k []).any fun t => (t.conApp.map (·.1)) == some c
  (List.range n).flatMap fun m => ps.flatMap fun (tc, c) =>
    let P := G.pairPart c
    let fits (k : Nat) : Bool := tc.argNeeds.all (has k)
    (if fits n then [V.addedFor P [.tvar m, .tvar n] (classes.getD m [] ++ classes.getD n [])] else []) ++
    (if fits m then [V.addedFor P [.tvar n, .tvar m] (classes.getD n [] ++ classes.getD m [])] else [])

/-- The entries written for one type, read at the type `ty` whose structures are `cls` (a
type that a sentence binds, with the classes of its noun). -/
def instancesAt (V : Vocab) (ty : Ty) (cls : List Ty) : Vocab := V.instancesFor [ty] cls

/-- The classes of a type between which and another the entries about maps are read: of
a type that the article binds, the classes it was bound with (`classes`, of the types bound
so far, in their order); of another type, its own (`tyClasses`). -/
def classesAt (V : Vocab) (classes : List (List Ty)) : Ty → List Ty
  | .tvar m => classes.getD m []
  | u => ((V.tyClasses.find? fun e => e.1 == u).map (·.2)).getD []

/-- The entries about types built from two types (`TyCon.pairs`: matrices) that name a map and
are written for three types, read for a map from `a` to `b` with each of the types `ks` as the
third: `[a, c, b]` (a map of the coefficients of a matrix indexed by `c` into another ring,
`Matrix.map`) and `[c, b, a]` (a map of another index set into the one of a matrix over `c`,
`Matrix.submatrix`). Only the entries about such types, as `pairsAt`, and each where its
constants find their classes. -/
def pairMapsAt (V : Vocab) (classes : List (List Ty)) (a b : Ty) (ks : List Nat) : List Added :=
  let cs := V.pairCons.map (·.2)
  if cs.isEmpty then [] else
  let G := V.generic
  let P := G.aboutAny cs
  ks.flatMap fun k =>
    let c : Ty := .tvar k
    if c == a || c == b then [] else
    let cl := V.classesAt classes a ++ V.classesAt classes b ++ classes.getD k []
    [V.addedFor P [a, c, b] cl, V.addedFor P [c, b, a] cl]

/-- The entries of `G` written for four types (`par 3` occurs in them). -/
def fourEntries (G : Generic) : Generic :=
  let h : Ty → Bool := Ty.hasParAt 3
  -- (from the part of the entries for four types or more, where `G` has it)
  let G := if G.parts.isSome then Generic.ofPart (G.forTypes 4) else G
  G.keep (fun a => h a.ty || a.pred.anyTy h) (fun n => h n.ty || n.pred.anyTy h)
    (fun m => h m.ty || m.pred.anyTy h) (fun n => h n.ty || n.value.anyTy h) (fun _ => false) Vocab.mayBeFour

/-- The entries written for four types, read at each of the quadruples `qs` of types (two
maps between four types, `$f\colon X\to Y$` and `$g\colon Z\to W$`, at `[X, Y, Z, W]`; two maps
from one type into two modules over the same scalars, at `[I, M, N, R]`). Only the entries in
which `par 3` occurs are looked at, each where its constants find their classes, so that a
vocabulary without such entries is as it was. -/
def foursAt (V : Vocab) (classes : List (List Ty)) (qs : List (List Ty)) : List Added :=
  if qs.isEmpty then [] else
  let G := V.generic
  let P := fourEntries G
  if P.nouns.isEmpty && P.mods.isEmpty && P.adjectives.isEmpty && P.notions.isEmpty then [] else
  qs.map fun q => V.addedFor P q (q.flatMap (V.classesAt classes))

/-- The entries of `G` written for four types (`fourEntries`) about the product of two of
them: those one of whose constants needs the class `pc` of the product at the types `par 1`,
`par 2` and `par 0` (the class of the projections, `Pairs (par 1) (par 2) (par 0)`). -/
def productFourEntries (V : Vocab) (pc : Ty) (G : Generic) : Generic :=
  let F := fourEntries G
  let nt := V.needsTree
  let about (t : Tm) : Bool := (V.needsIn nt t).contains pc
  F.keep (fun a => about a.pred) (fun n => about n.pred) (fun m => about m.pred)
    (fun n => about n.value) (fun _ => false)

/-- The entries of four types about a product (`productFourEntries`), read at each of the
quadruples `qs` (`[p, a, b, s]`: the product `p` of `a` and `b`, and another type `s`), each
where its constants find their classes. A vocabulary without such entries is as it was. -/
def productFoursAt (V : Vocab) (classes : List (List Ty)) (pc : Ty) (qs : List (List Ty)) : List Added :=
  if qs.isEmpty then [] else
  let P := V.productFourEntries pc V.generic
  if P.nouns.isEmpty && P.mods.isEmpty && P.adjectives.isEmpty && P.notions.isEmpty then [] else
  qs.map fun q => V.addedFor P q (q.flatMap (V.classesAt classes))

/-- The entries of `G` about tensor products: those one of whose constants needs the class `tc`
of the tensor products (`Leanify.Types.MNTensorOf R M N T`), at any of its types. -/
def tensorEntries (V : Vocab) (tc : Nat) (G : Generic) : Generic :=
  let nt := V.needsTree
  let about (t : Tm) : Bool := (V.needsIn nt t).any fun c => (c.conApp.map (·.1)) == some tc
  G.keep (fun a => about a.pred) (fun n => about n.pred || (n.arg.any fun a => about a.2.2) || (n.arg2.any fun a => about a.2.2))
    (fun m => about m.pred) (fun n => about n.value) (fun _ => false) (mayNeed tc)

/-- The entries about tensor products (`tensorEntries`), read at each of the tuples `qs` of types
(`Elab.ensureTensorEntries`: a tensor product, its ring and its factors, and another tensor
product with its factors), each where its constants find their classes. An entry is read at the
tuples of as many types as it has parameters (`instancesFor`). A vocabulary without such entries
is as it was. -/
def tensorsAt (V : Vocab) (classes : List (List Ty)) (tc : Nat) (qs : List (List Ty)) : List Added :=
  if qs.isEmpty then [] else
  let P := V.tensorEntries tc V.generic
  if P.nouns.isEmpty && P.mods.isEmpty && P.adjectives.isEmpty && P.notions.isEmpty then [] else
  qs.map fun q => V.addedFor P q (q.flatMap (V.classesAt classes))

/-- The entries written for two types, read for the maps from `a` to `b`. -/
def mapsAt (V : Vocab) (classes : List (List Ty)) (a b : Ty) : Added :=
  V.addedFor V.generic [a, b] (V.classesAt classes a ++ V.classesAt classes b)

/-- The entries that `W` has after those of `V`, where `W` is `V` with more types or maps
read, or more words that the article defines: reading a type or a map only adds entries
(`instancesFor`). -/
def entriesAfter (V W : Vocab) : Vocab :=
  { adjectives := W.adjectives.drop V.adjectives.length
    nouns := W.nouns.drop V.nouns.length
    mods := W.mods.drop V.mods.length
    notions := W.notions.drop V.notions.length
    methods := W.methods.drop V.methods.length
    methodTys := W.methodTys.drop V.methodTys.length
    symbols := W.symbols.drop V.symbols.length
    generic := V.generic.entriesAfter W.generic
    globNeeds := W.globNeeds.drop V.globNeeds.length
    -- (a category of the vocabulary that a sentence names, `Elab.ensureCategory`)
    tyClasses := W.tyClasses.drop V.tyClasses.length }

/-- The vocabulary with entries that the article writes for every type (a notion that it
defines for the elements of a group `G` is one of the elements of every group): they are
read at each of the types `tys` bound so far, with the structures of each, as `instancesFor`
reads them at the types that are bound from here on. -/
def withGeneric (V : Vocab) (G : Generic) (tys : List (Ty × List Ty)) : Vocab :=
  { V.withAdded (tys.map fun e => V.addedFor G [e.1] e.2) with generic := V.generic.append G }

/-- A reading with the names of the vocabulary's types (`\mathsf{T}_{k}` is the `k`-th). -/
def texTypes (V : Vocab) (s : String) : String :=
  let s := V.types.zipIdx.foldl (fun s (n, k) => s.replace s!"\\mathsf\{T}_\{{k}}" (Codes.toString n)) s
  -- (and of its classes: `\mathsf{C}_{c}` is the `c`-th)
  -- (by its Lean name; a class of the vocabulary's own model without the namespace)
  V.tycons.zipIdx.foldl (fun s (c, k) => s.replace s!"\\mathsf\{C}_\{{k}}" ("\\operatorname{" ++
    (let n := Codes.toString c.lean; if n.startsWith "Leanify.Types." then (n.drop 14).toString else n) ++ "}")) s

/-- The entries of `V`, as the field `f`. -/
def tag (f : Codes) (V : Vocab) : Vocab :=
  -- an entry's own sense (`natural number`, `with 0`) is kept after the field
  let t (g : Codes) : Codes := if g.isEmpty then f else f ++ [32, 40] ++ g ++ [41]
  { V with nouns := V.nouns.map (fun n => { n with field := t n.field }),
           mods := V.mods.map (fun m => { m with field := t m.field }),
           notions := V.notions.map (fun n => { n with field := t n.field }),
           adjectives := V.adjectives.map (fun a => { a with field := t a.field }),
           symbols := V.symbols.map (fun s => { s with field := t s.field }),
           generic := { V.generic with
             kinds := V.generic.kinds.map (fun n => { n with field := t n.field }),
             kindMods := V.generic.kindMods.map (fun m => { m with field := t m.field }),
             nouns := V.generic.nouns.map (fun n => { n with field := t n.field }),
             mods := V.generic.mods.map (fun m => { m with field := t m.field }),
             notions := V.generic.notions.map (fun n => { n with field := t n.field }),
             adjectives := V.generic.adjectives.map (fun a => { a with field := t a.field }),
             symbols := V.generic.symbols.map (fun s => { s with field := t s.field }) } }

end Vocab

/-! ## Notions that an article uses and does not define

An article may use a noun that neither it nor its vocabulary defines (*graph*, *matroid*).
It names such nouns in its preamble, as an option of the package:
`\usepackage[notions={graph, finite graph, vertex (vertices)}]{leanify}`. Nothing is
printed for this in the article. A noun of the list is a kind of object of its own: a base
type without a Lean meaning. An entry that ends with a noun (`finite graph`, `admissible
integer`) is an adjective of that noun: a predicate without a meaning. Statements about
them are read as about any other noun, and what is proved about them is proved for
whatever they mean, because Lean knows nothing of them (`#leanify_semantics` declares them
as `opaque` constants). The reports list them as not defined here. -/

/-- A noun or an adjective that the article uses without defining it. -/
structure Declared where
  words : List Codes
  /-- The plural, if the article gives it (`vertex (vertices)`); else by rule. -/
  plural : List Codes := []
  /-- A word for a real number (`degree`, `distance`: the option `quantities`), not a kind of
  object of its own. -/
  number : Bool := false
  /-- A noun whose objects these are (`Kripke frame`, a kind of `pair`): the new noun is of
  that noun's type, with a property that Lean knows nothing of. -/
  base : List Codes := []
  /-- The vocabulary has these words already, and keeps its meaning of them. -/
  had : Bool := false
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

namespace Declared

private def trim (c : Codes) : Codes :=
  ((c.dropWhile (· == 32)).reverse.dropWhile (· == 32)).reverse

/-- Lower-case words of letters; `none` for anything else. -/
private def wordsOf (c : Codes) : Option (List Codes) :=
  let ws := ((c.splitOn 32).filter (!·.isEmpty)).map fun w => w.map fun x => if 65 ≤ x && x ≤ 90 then x + 32 else x
  if ws.isEmpty || ws.any (fun w => w.any fun x => !(97 ≤ x && x ≤ 122)) then none else some ws

/-- The parts of a list at the commas outside braces and parentheses. -/
private def splitTop : Nat → Codes → Codes → List Codes → List Codes
  | _, [], cur, acc => (cur.reverse :: acc).reverse
  | d, c :: cs, cur, acc =>
    if c == 44 && d == 0 then splitTop d cs [] (cur.reverse :: acc)
    else splitTop (if c == 123 || c == 40 then d + 1 else if c == 125 || c == 41 then d - 1 else d) cs (c :: cur) acc

/-- The text of an optional argument up to its closing bracket, and what follows. -/
private def bracket : Nat → Codes → Codes → Option (Codes × Codes)
  | _, [], _ => none
  | d, c :: cs, acc =>
    if c == 93 && d == 0 then some (acc.reverse, cs)
    else bracket (if c == 123 then d + 1 else if c == 125 then d - 1 else d) cs (c :: acc)

/-- A line without its comment. -/
private def uncomment : Codes → Codes
  | [] => []
  | 92 :: c :: cs => 92 :: c :: uncomment cs
  | 37 :: _ => []
  | c :: cs => c :: uncomment cs

/-- The options of `\usepackage[OPTIONS]{leanify}` in the text of a preamble. -/
private def packageOptions : Nat → Codes → Option Codes
  | 0, _ => none
  | _, [] => none
  | f + 1, c :: cs =>
    if c == 92 && cs.take 10 == w!"usepackage" then
      match (cs.drop 10).dropWhile (· == 32) with
      | 91 :: r =>
        match bracket 0 r [] with
        | some (opts, r') =>
          match r'.dropWhile (· == 32) with
          | 123 :: r'' =>
            let names := ((r''.takeWhile (· != 125)).splitOn 44).map trim
            if names.contains w!"leanify" then some opts else packageOptions f cs
          | _ => packageOptions f cs
        | none => packageOptions f cs
      | _ => packageOptions f cs
    else packageOptions f cs

/-- The entries of the option `key` (`notions`, `quantities`) of `leanify.sty` in the preamble
of an article (its lines before `\begin{document}`), as the article writes them. -/
def entriesOf (preamble : List Codes) (key : Codes := w!"notions") : List Codes :=
  -- (a tab and the line ends of Windows are spaces)
  let text := ((preamble.map uncomment).intersperse [32] |>.flatten).map fun (c : Nat) =>
    if c == 9 || c == 13 then 32 else c
  match packageOptions (text.length + 1) text with
  | none => []
  | some opts =>
    (splitTop 0 opts [] []).flatMap fun o =>
      let o := trim o
      if trim (o.takeWhile (· != 61)) != key then [] else
      let v := trim ((o.dropWhile (· != 61)).drop 1)
      let v := match v with
        | 123 :: r => (match r.reverse with | 125 :: r' => r'.reverse | _ => v)
        | _ => v
      ((splitTop 0 v [] []).map trim).filter (!·.isEmpty)

/-- The words of a name as it is printed: `left\ -\ tail` is `left-tail`. -/
def shown (ws : List Codes) : Codes :=
  let rec go : List Codes → Codes
    | [] => []
    | [w] => w
    | w :: v :: r => if v == [45] then w ++ [45] ++ go r else w ++ [92, 32] ++ go (v :: r)
  go ws

/-- An entry `words` or `words (plural words)`. -/
def ofEntry (e : Codes) : Option Declared := do
  let e := trim e
  let ws ← wordsOf (e.takeWhile (· != 40))
  match (e.dropWhile (· != 40)).drop 1 with
  | [] => some { words := ws }
  | r => do
    let pl ← wordsOf (r.takeWhile (· != 41))
    some { words := ws, plural := pl }

/-- The notions an article declares, and the entries of its list that are not read (an
entry is words of letters, with an optional plural in parentheses). -/
def ofPreamble (preamble : List Codes) : List Declared × List Codes :=
  let es := entriesOf preamble
  -- (`quantities={degree, distance}`: words for real numbers that the article does not define)
  let ns := entriesOf preamble w!"quantities"
  (es.filterMap ofEntry ++ ns.filterMap (fun e => (ofEntry e).map fun d => { d with number := true }),
   (es ++ ns).filter fun e => (ofEntry e).isNone)

/-- The plural of a noun by rule (`graph`: `graphs`, `family`: `families`, `class`: `classes`). -/
def pluralOf (d : Declared) : List Codes :=
  if !d.plural.isEmpty then d.plural else
  match d.words.reverse with
  | [] => []
  | w :: rest =>
    let vowel (x : Nat) : Bool := [97, 101, 105, 111, 117].contains x
    let w' := match w.reverse with
      | 121 :: c :: r => if vowel c then w ++ [115] else (c :: r).reverse ++ w!"ies"
      | 115 :: _ | 120 :: _ | 122 :: _ => w ++ w!"es"
      | 104 :: 99 :: _ | 104 :: 115 :: _ => w ++ w!"es"
      | _ => w ++ [115]
    (w' :: rest).reverse

/-- `finite field` as `FiniteField`. -/
def ident (ws : List Codes) : Codes :=
  -- (words of letters: a hyphen between words is left out)
  ((ws.filter fun w => !w.isEmpty && w.all fun x => (97 ≤ x && x ≤ 122) || (65 ≤ x && x ≤ 90)).map fun w => match w with | c :: r => (if 97 ≤ c && c ≤ 122 then c - 32 else c) :: r | [] => []).flatten

end Declared

namespace Vocab

/-- The field of the notions that an article declares. -/
def articleField : Codes := w!"article"

/-- The Lean meaning of a declared notion is none: the name `@Name` asks
`#leanify_semantics` for an opaque constant of the article. -/
def isDeclaredName (c : Codes) : Bool := c.head? == some 64

/-- `V` with one more notion. A phrase that ends with a noun of `V` (the longest such
ending) is an adjective of that noun; any other phrase is a noun with a type of its own.
A phrase that `V` has already is not added. -/
def declareOne (V : Vocab) (d : Declared) : Vocab :=
  let ph (ws : List Codes) : Phrase := ws.map PItem.w
  if V.nouns.any (fun n => n.sing == ph d.words) then V else
  -- (nor a phrase that it has for every type of an article, `path` of a graph)
  if (V.generic.kinds ++ V.generic.nouns).any (fun n => n.sing == ph d.words) then V else
  -- a word for a real number: a noun of real numbers that says nothing about them
  if d.number then
    { V with nouns := V.nouns ++ [{
        sing := ph d.words, plural := ph d.pluralOf, ty := Ty.real,
        pred := Tm.lam .real .tt .tt, field := articleField, doc := "a real number, not defined in the article" }] }
  else
  -- a noun of the objects of another noun (`base`): of its type, with an opaque property
  if let some n := (if d.base.isEmpty then none else V.nouns.find? fun n => n.sing == ph d.base) then
    let c := V.consts.length
    let pad (xs : List Codes) : List Codes := xs ++ List.replicate (c - xs.length) []
    { V with
      consts := V.consts ++ [.fn n.ty .prop]
      constNames := pad V.constNames ++ [w!"\\operatorname{" ++ Declared.shown d.words ++ w!"}(#)"]
      constLean := pad V.constLean ++ [[64] ++ Declared.ident d.words]
      nouns := V.nouns ++ [{
        sing := ph d.words, plural := ph d.pluralOf, ty := n.ty, arg := n.arg,
        -- (one of the objects of the noun, with the property)
        pred := if n.onDomain then Tm.const c else
          Tm.lam n.ty .tt (.and (.app n.pred (.loc 0)) (.app (.const c) (.loc 0))),
        field := articleField, doc := "defined in the article in words that are not read" }] }
  else
  -- the noun at the end, the longest first
  let ending : Option (List Codes × Noun) :=
    (List.range d.words.length).drop 1 |>.findSome? fun p =>
      (V.nouns.find? fun n => n.sing == ph (d.words.drop p)).map fun n => (d.words.take p, n)
  match ending with
  | some (adj, n) =>
    if V.mods.any (fun m => m.prenominal && m.phrase == ph adj && m.ty == n.ty) then V else
    let c := V.consts.length
    let pad (xs : List Codes) : List Codes := xs ++ List.replicate (c - xs.length) []
    let nounName := (n.sing.filterMap fun p => match p with | .w w => some w | _ => none)
    { V with
      consts := V.consts ++ [.fn n.ty .prop]
      constNames := pad V.constNames ++ [w!"\\operatorname{" ++ Declared.shown adj ++ w!"}(#)"]
      constLean := pad V.constLean ++ [[64] ++ Declared.ident (adj ++ nounName)]
      mods := V.mods ++ [{
        phrase := ph adj, prenominal := true, ty := n.ty, pred := Tm.const c,
        field := articleField, doc := s!"{Codes.toString ((d.words.intersperse [32]).flatten)}, not defined in the article" }] }
  | none =>
    let k := V.types.length
    let name := Declared.ident d.words
    { V with
      types := V.types ++ [w!"\\mathrm{" ++ name ++ w!"}"]
      typeLean := V.typeLean ++ List.replicate (k - V.typeLean.length) ([], []) ++ [([64] ++ name, [])]
      nouns := V.nouns ++ [{
        sing := ph d.words, plural := ph d.pluralOf, ty := Ty.base k,
        pred := Tm.lam (.base k) .tt .tt, field := articleField, doc := "not defined in the article" }] }

/-- `V` with the notions that an article declares. -/
def declare (V : Vocab) (ds : List Declared) : Vocab := ds.foldl declareOne V

/-- The words `nonX` and `non-X` of a text (as `nonX`, lower-cased), in order of their
first use. -/
def nonWords (src : List Codes) : List Codes :=
  let letter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
  let low (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c
  let rec scan : Nat → Bool → List Nat → List Codes → List Codes
    | 0, _, _, acc => acc
    | _ + 1, _, [], acc => acc
    | f + 1, afterLetter, c :: cs, acc =>
      if !afterLetter && (c == 110 || c == 78) && cs.take 2 == [111, 110] then
        let r := cs.drop 2
        let r := match r with | 45 :: r' => r' | _ => r
        let x := r.takeWhile letter
        if x.length ≥ 3 then
          let w := w!"non" ++ x.map low
          scan f true (r.drop x.length) (if acc.contains w then acc else acc ++ [w])
        else scan f true cs acc
      else scan f (letter c) cs acc
  src.foldl (fun acc l => scan (l.length + 1) false l acc) []

/-- `V` with the adjectives `nonX` (also written `non-X`) of the words `ws`: the negation of
each one-word modifier and adjective `X` whose negation the vocabulary does not name
itself for that type. `positive`, `negative`, `increasing` and `decreasing` are left out: their `non`
words are no negations (`nonnegative`, `nondecreasing`), and the vocabulary has them where
they are meant. -/
def negations (V : Vocab) (ws : List Codes) : Vocab :=
  let kept := [w!"positive", w!"negative", w!"increasing", w!"decreasing"]
  if ws.isEmpty then V else
  let neg (ty : Ty) (p : Tm) : Tm := .lam ty .tt (.not (.app p (.loc 0)))
  let mods := ws.flatMap fun w =>
    let x := w.drop 3
    if kept.contains x then [] else
    V.mods.filterMap fun m =>
      -- (not where the vocabulary has the word for that type: `nonnegative`, `nonzero`)
      if m.phrase == [.w x] && !m.onDomain && !m.onCodomain &&
          !V.mods.any (fun m' => m'.phrase == [.w w] && m'.ty == m.ty) then
        some { m with phrase := [.w w], pred := neg m.ty m.pred, doc := s!"not {Codes.toString x}" }
      else none
  let adjs := ws.flatMap fun w =>
    let x := w.drop 3
    if kept.contains x then [] else
    V.adjectives.filterMap fun a =>
      if a.words == [x] && !a.onDomain && !a.onCodomain &&
          !V.adjectives.any (fun a' => a'.words == [w] && a'.ty == a.ty) then
        some { a with words := [w], pred := neg a.ty a.pred }
      else none
  { V with mods := V.mods ++ mods, adjectives := V.adjectives ++ adjs }

/-- The vocabulary an article is read with: `V` and the notions of its preamble, and the
negations `nonX` of its adjectives that the article uses. -/
def forArticle (V : Vocab) (src : List Codes) : Vocab :=
  let k := (src.findIdx? fun l => l.take 16 == w!"\\begin{document}").getD src.length
  (V.declare (Declared.ofPreamble (src.take k)).1).negations (nonWords (src.drop k))

/-- The nouns and adjectives that the article declares (`graph`, `finite graph`). -/
def declaredPhrases (V : Vocab) : List Codes :=
  let text (p : Phrase) : Codes := ((p.filterMap fun i => match i with | .w w => some w | _ => none).intersperse [32]).flatten
  (V.nouns.filter (·.field == articleField)).map (fun n =>
      text n.sing ++ (if n.ty == .real then w!" (a number)" else [])) ++
    (V.mods.filter (·.field == articleField)).map fun m => Codes.ofString ((m.doc.splitOn ",").headD "")

/-- The declared nouns and adjectives with an opaque property, as `declaredPhrases` names them, each with the constants of the property. -/
def declaredProperties (V : Vocab) : List (Codes × List Nat) :=
  let rec opaqueOf : Tm → List Nat
    | .const c => if isDeclaredName (V.constLean.getD c []) then [c] else []
    | .lam _ _ b => opaqueOf b
    | .and p q => opaqueOf p ++ opaqueOf q
    | .app f _ => opaqueOf f
    | _ => []
  let text (p : Phrase) : Codes := ((p.filterMap fun i => match i with | .w w => some w | _ => none).intersperse [32]).flatten
  ((V.nouns.filter (·.field == articleField)).map (fun n => (text n.sing, opaqueOf n.pred)) ++
    (V.mods.filter (·.field == articleField)).map fun m => (Codes.ofString ((m.doc.splitOn ",").headD ""), opaqueOf m.pred)).filter (!·.2.isEmpty)

end Vocab

/-! ## Writing phrases

`phrase!"probability measure $v$ on $[0,1]^2$"` is the phrase literal: words are
lower-cased, `$v$` is the bound variable and any other formula is fixed. The
lexer runs when the vocabulary is elaborated, so that the kernel never lexes
vocabulary phrases. -/

open Lean Elab Term Meta in
/-- The phrase items of a string (run by the elaborator of `phrase!`). -/
def phraseOf (s : String) : Except String Phrase := do
  let some toks := lex [] (Codes.ofString s) | throw s!"cannot lex phrase {s}"
  let rec go : Nat → List PTok → Phrase → Except String Phrase
    | 0, _, _ => throw "phrase too long"
    | _ + 1, [], acc => pure acc.reverse
    | f + 1, t :: ts, acc =>
      -- (`non-unital`: one word, `nonunital`, as the reader writes the sentence, `Lex.nonJoin`)
      match Lex.nonJoin (t :: ts) with
      | some (w, rest) => go f rest (.w w :: acc)
      | none =>
      match t.tok with
      | .word w => go f ts (.w (w.map fun x => if 65 ≤ x && x ≤ 90 then x + 32 else x) :: acc)
      | .mopen =>
        let body := ts.takeWhile (fun p => p.tok != .mclose)
        let rest := ts.drop (body.length + 1)
        match Math.simplify (body.length + 1) body with
        | some [.id [118]] => go f rest (.v :: acc)
        | some ms =>
          if ms.contains (.id [118]) then
            -- split at the arguments `v`
            let segs := ms.foldl (fun (acc : List (List MTok)) t =>
              if t == .id [118] then [] :: acc
              else match acc with
                | cur :: more => (cur ++ [t]) :: more
                | [] => [[t]]) [[]]
            go f rest (.f segs.reverse :: acc)
          else go f rest (.m ms :: acc)
        | none => throw s!"cannot read the formula in phrase {s}"
      | .punct 39 => go f ts acc
      -- a hyphen (`prime-counting`, `$v$-th`): the word `-`, which matches the hyphen
      | .punct 45 => go f ts (.w [45] :: acc)
      -- a comma (`with vertices $v$, $v$ and $v$`): the word `,`, which matches the comma
      | .punct 44 => go f ts (.w [44] :: acc)
      -- a slash (`M/M/1 queue`): the word `/`, which matches the slash
      | .punct 47 => go f ts (.w [47] :: acc)
      | _ => throw s!"unexpected token in phrase {s}"
  go (toks.length + 1) toks []

syntax:max "phrase!" str : term

open Lean Elab Term Meta in
elab_rules : term
  | `(phrase! $s:str) => do
    match phraseOf s.getString with
    | .ok p => pure (toExpr p)
    | .error e => throwError e

end Leanify
