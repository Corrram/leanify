import Leanify.Grammar
import Leanify.Vocab

/-! # Elaboration: the fixed readings of the grammar

Every construction of `Grammar` has exactly one reading, given here. Symbols
introduced by the article are *definitions*: their meaning is their defining
formula, nothing else. Applying a symbol outside the domain stated in its
definition is recorded as a definedness condition, never silently allowed.

Readings (`x`, `y` range over the domain of the noun or binder):
* `let S denote the class of Ns, that is, NP` — `S := {F | NP(F)}`; `N` names `S`.
* `For a N $x$, the NAME is $X(…) := e$` — defines `X` on `N`; further `= e'` are claims.
* `define $f:A\to B$ by …` — defines `f` on `A`; `f(A) ⊆ B` is a claim.
* `We say that a N $x$ is P of a M $y$ if φ for all …` — defines the relation `P`.
* `exactly one N $x$ with φ satisfies ψ` — `∃x∈N, φ ∧ ψ ∧ ∀y∈N, φ(y) ∧ ψ(y) → y = x`;
  following clauses about `its …` are inside this scope.
* `X is the only N with φ` — `X ∈ N ∧ φ(X) ∧ ∀y∈N, φ(y) → y = X`.
* `The maximum $F=m$ is attained only by X` — `∀x, F(x) ≤ m`, `X` is in the domain,
  `F(X) = m`, and `F(x) = m → x = X` (minimum: `≥`).
* `$λ$ increases bijectively from A onto B` — maps `A` into `B`, strictly increasing, onto `B`.
* `On I, … its derivative $d$ is positive for φ` — the derivative within `I` of the
  preceding right-hand side is `d`, and `φ → d > 0`.
* `φ for every $x\in A$, with equality only at ψ` — `∀x∈A, φ ∧ (a = b → ψ)` for the
  inequality `a ≤ b` of `φ`.
* `no N other than X attains the maximum` — `∀y∈N, F(y) = m → y = X`.
* `the map $λ$ sends F to G` — `∀x, F(λ x) = G(x)`.
* `only X attains it` — `X` attains the topic extremum, and no other element does.
* `X is P of Y` — the article's relation `P` holds of `X` and `Y`.
* `fix $b\in B$ and set|put|define DEFS` — the definitions under the binder `b`, which
  stays bound for the following sentences of the section.
* `For $b\in B$, set $f(x)\coloneqq e$` where the symbol `f` does not show `b` —
  `f` takes `b` as an implicit parameter, supplied from the scope at each use.
* a family defined again on a further parameter domain — one family on the union,
  defined only if no parameter lies in both domains.
* `define continuous functions $f:A\to\R$ by $f(a)=c$ and $f'(x)=g(x)$` —
  `f(x) = c + ∫_a^x g` for `x ∈ A`, defined when `g` is integrable there; where
  no piece of a piecewise `g` applies, the integrand is `0`.
* `every $(x,z)\in A^2$ satisfies $a\ge b$`, then `equality holds exactly on $S$`
  (`when φ`) — `∀ x z ∈ A, a = b ↔ (x,z) ∈ S` (`↔ φ`).
* `Both constants are sharp.` — each inequality `a ≤ b` of the preceding claim about every
  element of a domain cannot be improved: `∀ ε > 0, ∃ x, b - a < ε`.
* `$S$ is compact, convex, centrally symmetric` (a set of the plane), `$f$ is
  continuous, concave, strictly increasing` (on the domain of its definition).
* `Let $x\in A$.` in a result — `x` ranges over `A` in the rest of the result; a
  later `If φ,` about `x` is a hypothesis.
* `We call a copula $C$ NAME (ABBR) if φ.`, `$C$ is called NAME if φ.` — the
  article's notion `NAME` (also `ABBR`) of copulas: `λ C, φ`. Later `$C$ is NAME`,
  `every NAME copula is NAME'`, `an ABBR copula $C$` use it.
* `…, the map $x\mapsto e$, $x\in D$, is non-increasing` — `∀ x y ∈ D, x ≤ y → e(y) ≤ e(x)`.
* A definition inside a result (`Let $a,b\in A$, and let $G\coloneqq\sqrt{ab}$.`), in
  a claim (`the geometric mean $G\coloneqq\sqrt{ab}$ is at most …`) or after it
  (`…, where $d\coloneqq\sqrt a-\sqrt b$`) — a definition whose implicit parameters
  are the variables of its context that it uses, local to the result and its proof.
-/
namespace Leanify
open Grammar

structure Glob where
  key : Codes
  ty : Ty
  /-- Domain predicates of the curried arguments (`none`: the whole type). -/
  doms : List (Option Tm)
  family : Bool
  /-- The number of subscripts of a family (`M_r`: one; `C_{r,g}`: two). -/
  indices : Nat := 1
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

inductive Role where
  | definition
  | statement (env : Nat)
  | step (env : Nat)
  | text
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Claim where
  sent : Nat
  body : Tm
  role : Role
  cites : List Codes
  premises : List Nat
  /-- Made under a hypothesis that the proof refutes (`Suppose, for contradiction, …`,
  or the assumption that a contradiction ends): its hypotheses are not meant to hold
  together. For every other claim they should, and the report says whether they do. -/
  refuted : Bool := false
  /-- The letters of the variables that the body binds first, outermost first (those of the
  result and of the sentence; an empty one: a variable without a letter of the article). For
  the Lean statement, which names its variables by them; they say nothing about the claim. -/
  vars : List Codes := []
  /-- Of a claim of a result: what the result says of objects that the claim does not use, and of
  which the claim has nothing (`Let $z\in\mathbb{R}$ with $z^2<0$.` before `Then $1=1$.`): the
  letters, with the sentence of a hypothesis (`0`: the sentence that binds the letter; `n + 1`:
  the sentence `n`). `none`: not known. For the findings only (`Doc.unusedHyps`); it says nothing
  about the claim. -/
  without : Option (List (Nat × List Codes)) := none
  /-- Sentence indices of explicit hypotheses wrapped around this clause. -/
  hypothesisSources : List Nat := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Err where
  code : Nat
  detail : Codes
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

inductive Outcome where
  | prose
  | failed (e : Err)
  | compiled (defs : List Nat) (claims : List Nat)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- Error codes (rendered by the driver). -/
def E.undefined := 1
def E.type := 2
def E.unsupported := 3
def E.noun := 4
def E.label := 5
def E.free := 6
def E.redefined := 7
def E.referent := 8
def E.shadow := 9
/-- The sentence has the form of an open construction (`$x$ is NAME`), but its words are
not a notion of the article: it is prose. -/
def E.prose := 10
/-- A phrase has several meanings in the article's vocabulary (in different fields). -/
def E.ambiguous := 11
/-- A convention lets constants depend on a phrase that is neither a variable nor the
fixed data. -/
def E.dependence := 12
/-- A finding whose detail is the whole message: what was not read, and how to write it. -/
def E.finding := 13
/-- A noun phrase whose noun the article or its vocabulary know, with words that are not
read. The detail is the whole message, as for a finding. -/
def E.nounWords := 14
/-- A finding about a wording that has two readings, or whose words would lose a domain: no other
wording of the sentence is tried (`Leanify/Natural.lean`). -/
def E.final := 15
/-- A finding about words that every wording of the sentence would misread (`smooth` of a function on `[0,1]`, where the vocabulary
speaks of the line): neither another wording nor a split of the sentence is tried. -/
def E.stop := 16

/-- A finding after which no other wording of the sentence as it stands is tried. -/
def Err.isFinal (e : Err) : Bool := e.code == E.final || e.code == E.stop

/-- The detail is a message about what the sentence says, whether or not other wordings are tried. -/
def Err.isFinding (e : Err) : Bool := e.code == E.finding || e.isFinal

abbrev Local := Codes × Ty
abbrev Scope := List Local

/-- A generic constant of the article's conventions: `Throughout, $C$ and $C_m$ denote
positive constants.`, `In the definitions below, $C_{j,I}>0$ and $b_{j,I}\ge0$ may depend
on $j,I$ and the fixed data, and are uniform in $\ell$.` -/
structure GenericConst where
  /-- The letter (`C` for `C`, `C_m`, `C_{j,I}`). -/
  base : Codes
  /-- 0: a real number, 1: positive, 2: non-negative. -/
  sign : Nat := 0
  /-- The variables it may depend on besides the indices in its subscript, when the
  convention lists them (`strict`); otherwise its indices and the fixed data. -/
  deps : List Codes := []
  strict : Bool := false
  /-- Whether it may depend on the fixed data (`Fix …`, `… are fixed`). -/
  fixedOk : Bool := true
  /-- Variables it does not depend on (`uniform in`, `independent of`). -/
  uniform : List Codes := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A field: a function of `space` spatial coordinates (and a last time coordinate
if `time`), real-valued (`dim = 1`) or with `dim` components, the component index
(from 1) being its first argument. `doms` are the predicates of the coordinates'
domains (`[0,1)` for the time of `\mathbb{R}^3\times[0,1)`). -/
structure FieldInfo where
  dim : Nat
  space : Nat
  time : Bool
  doms : List (Option Tm)
  /-- On a torus `\mathbb{T}^n`: a function on `ℝⁿ` of period 1 in each spatial coordinate. -/
  periodic : Bool := false
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The number of coordinates of a field. -/
def FieldInfo.coords (i : FieldInfo) : Nat := i.space + (if i.time then 1 else 0)

/-- The topic extremum of a statement: the function's formula, its value, and
whether it is a maximum. -/
structure Extremum where
  isMax : Bool
  f : MT
  value : MT
  deriving Repr, Inhabited, Lean.ToExpr

/-- A bound variable: its name, type and domain predicate. -/
structure BindInfo where
  name : Codes
  ty : Ty
  pred : Option Tm
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- What the last claim states for every element of a domain, for a sentence about it (`The constant is sharp.`, `Equality holds if and only if $x=0$.`). -/
structure LastClaim where
  /-- The environment of the claim, the assumptions and cases that it stands in (`St.frames`), and the hypotheses under which it stands (their sentences). -/
  env : Nat
  frames : List Nat := []
  hyps : List Nat := []
  /-- The letters of the result before the claim, and the claim's own binders in their scope. -/
  front : List BindInfo
  binders : List BindInfo
  /-- The claim, if it is an inequality, and the inequalities of a claim about every element of a domain. -/
  ineq : Option MT := none
  bounds : List MT := []
  deriving Repr, Inhabited, Lean.ToExpr

/-- An item of a notation template: a fixed token, or the `k`-th argument. -/
inductive TItem where
  | fixed (t : Tok)
  | slot (k : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A sentence that is not read and that gives a notation another meaning (`Let $s(n)=n^2$ for every wibble $n$.`, `Compile.endNotations`). -/
structure Ended where
  /-- The result or proof where it says so (`none`: from there on). -/
  env : Option Nat
  /-- The finding for a sentence that uses the notation there. -/
  message : Codes
  /-- What it says of the letters in the places of the arguments: the type of the `k`-th one, and the set of which it is an element or (`true`) a
  subset (`e=\{x,y\}\in E`). The notation keeps its meaning for an argument of another kind (`F` of `Let $F\subseteq E$.`). -/
  kinds : List (Nat × Ty) := []
  sets : List (Nat × Bool × List Tok) := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A notation of the article (`We write $\mathbf E[X]$ for …`): formulas matching
`pat` are read as `repl`, with the arguments put in. -/
structure Template where
  pat : List TItem
  repl : List TItem
  /-- The variables that `repl` binds (`C` in `\min\{R(C) : C\in\mathcal C, …\}`): an
  argument that uses one of them would be captured, so the notation is not applied
  to it. -/
  binds : List Tok := []
  /-- The result or proof that declared it, where it is a notation of that one alone (its
  right side may name the variables of the result): the notation is read there and in the
  proof of the result. `none`: a notation of the article. -/
  env : Option Nat := none
  /-- The letters that `repl` takes from the text where the notation is declared (`a` of `We write $s(x)$ for $x+a$.`), with what the text says of
  them; of a definition, a constant or another notation, without a kind (`prop`). Where such a letter means another object, the notation is not
  read (`Compile.withNotations`). -/
  owes : List BindInfo := []
  /-- The conditions of the text on the letters of `owes`: the letter itself is `loc 0`, and the others are named (`Compile.aboutLetter`). A result that introduces
  the letter anew says as much of it, or the notation is not read there (`Compile.anewEnough`). -/
  says : List (Codes × List Tm) := []
  /-- The text had a letter with the name of the notation (`d` of `d(n)`) when it was declared: the letter does not hide the notation. -/
  over : Bool := false
  /-- A sentence has shown that the letters of `owes` are those that hold where the notation is used: `For every $a>0$, we have $s(1)>1$.` would say
  nothing of its `a` otherwise (`Natural.onlyIntroduced`). -/
  settled : Bool := false
  /-- There is no letter in `repl` but the arguments (`2n+1` of `a_n`): a relation about the notation says nothing about a letter of the text. -/
  closed : Bool := false
  /-- The arguments that are functions (`f` of `We write $\mathcal{L}f$ for the Laplace transform of $f$.`): `\mathcal{L}f(s)` is a value of
  `\mathcal{L}f`, while `\lg f(x)` is the notation for `f(x)`. -/
  maps : List Nat := []
  /-- The right side is a statement (`if $a<b$`, `for $a-b\in\mathbb{Z}$`, `Compile.statedBy`): a sign between two terms with this meaning is a
  relation. With a number or a set as its meaning it is an operation, also where the sign is an arrow (`We write $a\to b$ for $\max\{b-a,0\}$.`). -/
  states : Bool := false
  /-- The sentences that are not read and that give the notation another meaning. -/
  ended : List Ended := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A notation for a symbol between two terms (`We write $x\star y$ for $m(x,y)$.`, `We
write $x\preceq y$ if $f(x)=f(y)$.`), for an operation or a relation symbol without a
meaning of its own: the symbol, the names that stand for the two terms in `body`, and the
result or proof that declared it (`Template.env`). Read where the formula grammar has read
the two terms, so that they are what they are for a symbol that a sentence binds. -/
structure SymMacro where
  sym : Codes
  left : Codes
  right : Codes
  body : MT
  env : Option Nat := none
  /-- The type whose notation the symbol is (`Let $(G,\star)$ be a group.`: of `G`), where it
  is that of one type: between two of its elements, or of a subset of it as a domain. -/
  on : Option Nat := none
  /-- `Template.owes`. -/
  owes : List BindInfo := []
  /-- `Template.says`. -/
  says : List (Codes × List Tm) := []
  /-- `Template.settled`. -/
  settled : Bool := false
  /-- `Template.ended`. -/
  ended : List Ended := []
  deriving Repr, Lean.ToExpr, Inhabited

/-- A hypothesis of a result or a proof: `Assume that …`, or the heading of a case. -/
structure Hyp where
  /-- The list item it holds in (`0`: the whole result or proof). -/
  item : Nat
  /-- Made to be refuted (`Suppose, for contradiction, that …`). -/
  contra : Bool
  /-- The heading of a case. -/
  heading : Bool
  /-- The environment and the sentence that made it. -/
  env : Nat
  sent : Nat
  clause : Clause
  deriving Inhabited, Repr, Lean.ToExpr

/-- A range of a bound alone in an assumption (`Suppose that $f(x)>0$ for all $x>0$.`): the result, the letter, the bound, the formulas under it, and whether an earlier sentence says that the
letter is an integer (`Elab.heldSort`), which is settled where the assumption is made. -/
structure Settled where
  env : Nat
  name : Codes
  bound : MT
  under : List MT
  int : Option Bool
  deriving Inhabited, Repr, Lean.ToExpr

/-- How a sentence introduced a letter: by a condition (`If $x>0$, …`), by a range (`For every $x>0$, …`), or for the sentences after it
(`Let $x>0$.`). -/
inductive Introduced where
  | byIf | byFor | byLet
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- A letter of a result or a proof: the sentence that introduced it, how, the binder, and the conditions of the sentence after it that name
the letter (`with $x<y$`). -/
structure Opened where
  env : Nat
  name : Codes
  sent : Nat
  how : Introduced
  bind : Bind
  more : List MT := []
  /-- The subject of a statement about every such object, `Every set $A$ of integers is closed.`: the letter belongs to this statement, and a later `If $A$ is a finite set of real
  numbers, …` introduces it anew. -/
  subject : Bool := false
  /-- Whether the conditions of the sentence belong to the range: `1` where it has them behind `such that` or `with` alone (`For every integer $n$ such that $n$ is even, …`), so that they hold as
  long as the range does, and `2` where it has a condition behind `if` too. Otherwise each condition is a case of its own (`For every integer $n$, if $n$ is even, …`). -/
  ofRange : Nat := 0
  deriving Repr, Inhabited, Lean.ToExpr

/-- A condition of a claim about letters bound before it (`If $x>0$, …` after `Let $x$ be a real number.`): the sentence, the letters that it
is about, its sort (`Compile.conditionSort`), and the condition. `along`: the letters of statements of which the same condition says something else, `c` for
`$a<b$` of `If $c>0$ and $a<b$, …` (`Compile.wholeCondition`). -/
structure Said where
  env : Nat
  sent : Nat
  letters : List Codes
  sort : Nat
  clause : Clause
  along : List Codes := []
  deriving Repr, Inhabited, Lean.ToExpr

/-- What begins at a place of a result or a proof: an assumption (`plain`), one made to be refuted (`contra`), one that costs nothing (`costless`,
`We may assume that …`), one that is not read (`unread`); a case with its heading (`headed`), a part (`part`, `Proof of (b).`), a step (`step`) or a
direction (`side`, `Sufficiency.`) of a proof. -/
inductive Opening where
  | plain | contra | costless | unread | headed | part | step | side
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- Whether a heading begins there. -/
def Opening.isHeading : Opening → Bool
  | .headed | .part | .step | .side => true
  | _ => false

/-- A case that has ended (`Suppose first that …. Suppose now that …`): its conditions, the letters that its assumption introduced, as far as they are
numbers, and whether a contradiction has ended it. -/
structure PastCase where
  conds : Option (List Clause)
  letters : List BindInfo
  refuted : Bool
  deriving Inhabited, Repr, Lean.ToExpr

/-- A contradiction under a condition of its own sentence (`If $y>1$, then …, a contradiction.`): the result or the proof, the sentence, the sentence of the assumption
that it refutes for this case, and the conditions; `none` where they are not known, or where the sentence introduces a letter with them. -/
structure AbsurdCase where
  env : Nat
  sent : Nat
  frame : Nat
  conds : Option (List Clause)
  /-- The last of the cases: the assumption has ended with it. -/
  last : Bool := false
  deriving Inhabited, Repr, Lean.ToExpr

/-- The list item of a hypothesis about an object that a part of a proof has chosen, where this part has ended (`Compile.St.heading`): no sentence is in it. -/
def endedItem : Nat := 1999999999

/-- An assumption of a result or a proof, or the heading of one of its cases or parts, with what was in force before it: this is in force again where it
ends (`St.leave`). So the letters and the conditions that are introduced under an assumption end with it. -/
structure Frame where
  env : Nat
  /-- The list item it holds in (`0`: the whole result or proof). -/
  item : Nat
  /-- The sentence that made it. `Assume further that …` belongs to the assumption before it: the two are one frame. -/
  sent : Nat
  kind : Opening
  /-- What the assumption states, also where it introduces a letter with it (`Suppose $x\in A$.`). Nothing where only the reading of the letter is known. -/
  conds : Option (List Clause)
  /-- The letters that the assumption itself introduced (`Suppose $x\in A$.`). -/
  letters : List Codes
  /-- The first of several cases (`Suppose first that …`). -/
  first : Bool
  /-- The cases that this one follows, the latest first. -/
  before : List PastCase
  /-- A contradiction has ended this case: nothing holds under it any more. -/
  closed : Bool
  /-- The sort of a heading and its number (`Natural.Head`). -/
  label : List Codes
  binders : List BindInfo
  loose : List BindInfo
  hyps : List Hyp
  opened : List Opened
  said : List Said
  seqs : List (Codes × MT × MT)
  /-- The letters with two ranges, those that stay bound as the index of a definition, and the arguments that only an assumption names (`St`). -/
  twofold : List (Nat × Codes × Nat)
  ofDefs : List (Nat × Codes × Nat)
  openArguments : List (Nat × Codes × List Codes)
  deriving Inhabited, Repr, Lean.ToExpr

/-- What the words of a sentence say of the parts of its proof, noted before it is read (`Compile.placeOf`). -/
structure Place where
  /-- The heading in front of it: what begins there, whether all that the part before it has assumed ends, and its sort with its number. -/
  heading : Option (Opening × Bool × List Codes) := none
  /-- It speaks of all the cases before it (`In both cases, …`): how many these are (`0`: not said), and whether the sentence before it names them. -/
  cases : Option (Nat × Bool) := none
  /-- The same, where these words have been taken into account. -/
  all : Bool := false
  /-- What the words leave open. -/
  unclear : Option Codes := none
  /-- The sentence before it has a condition of its own (`If $B$, then $A$.`): `Conversely, …` is about this statement. -/
  given : Bool := false
  /-- A list of cases has ended before it, each of them with a contradiction. -/
  refuted : Bool := false
  deriving Inhabited, Repr, Lean.ToExpr

/-- A noun of the article for a tuple of objects (`A dynamical system is a pair $(X,T)$
where $X$ is a compact metric space and $T\colon X\to X$ is a continuous map.`): the words
of the noun, the names of the components as the definition writes them, and for each
component the noun phrase that binds it: its words, its formula (the name, or the name with
its signature), and a condition after it (`with …`). A sentence that binds a tuple by the
noun (`Let $(Y,S)$ be a dynamical system.`) binds its components by these phrases, with the
names of the tuple in place of those of the definition. -/
structure TupleNoun where
  name : List Codes
  comps : List (List Tok)
  parts : List (List PTok × List PTok × List PTok)
  deriving Inhabited, Repr, Lean.ToExpr

/-- Where the text puts a letter: the words of its noun phrase (`set of positive integers`, `subgroup`), whether the letter is a set, and the set that the phrase or its
formula names, `S` of `a subset of $S$`, `$A\subseteq S$` and `$x\in S$`, if that is not the whole line or type. -/
structure Origin where
  words : List Codes := []
  isSet : Bool := false
  inside : Option MT := none
  /-- The graph that the noun phrase of a vertex names: `G` of `a vertex $v$ of $G$`. -/
  graph : Option MT := none
  /-- The object that a description names: `G` of `the centre of $G$`. -/
  of : Option MT := none
  /-- What the text says of the letter: the words of its noun phrase with the conditions, and those of later sentences. -/
  said : List Codes := []
  deriving Inhabited, Lean.ToExpr

/-- What holds in a result or a proof in front of an item of a list: it holds again for the next item and behind the list. And what holds at the end of
the item, with the letters that it has introduced and its definitions. -/
structure ItemState where
  /-- The number of the item. -/
  item : Nat
  /-- The result or the proof. -/
  env : Nat
  /-- The first sentence of the item. -/
  sent : Nat
  binders : List BindInfo := []
  loose : List BindInfo := []
  hyps : List Hyp := []
  seqs : List (Codes × MT × MT) := []
  opened : List Opened := []
  said : List Said := []
  conds : List (Nat × List Nat) := []
  renewed : List (Nat × Codes × Option BindInfo) := []
  boundIn : List (Nat × Codes) := []
  ofText : List Codes := []
  /-- In front of the item: the letters with two ranges, those that stay bound as the index of a definition, and the arguments that only an assumption names (`St`). -/
  twofold : List (Nat × Codes × Nat) := []
  ofDefs : List (Nat × Codes × Nat) := []
  openArguments : List (Nat × Codes × List Codes) := []
  /-- In front of the item: the assumptions and cases, and the letters of those that have ended. -/
  frames : List Frame := []
  ended : List Codes := []
  /-- In front of the item: the letters in force there, and the number of the definitions so far. -/
  names : List Codes := []
  globs : Nat := 0
  /-- At its end: the letters that it has introduced, and its definitions. -/
  own : List Codes := []
  defs : List Nat := []
  deriving Inhabited, Repr, Lean.ToExpr

/-- A symbol of the vocabulary to which the article gives a meaning of its own in a sentence that is not read (`Throughout, $\log$ denotes the discrete
logarithm.`): the result for which it does (`none`: from there on), the symbol as the lookups name it (`usualMeaning`), as the sentence writes it, and the
sentence. -/
structure OwnMeaning where
  env : Option Nat
  key : Codes
  shown : Codes
  said : Codes
  deriving Inhabited, Repr, Lean.ToExpr

/-- The letters in force that the sentence which is read binds anew, `c` of `For all real numbers $a$ and $c$, …` after `Let $c>0$.`: those that it names beside
the phrase that introduces them, and those that stand in this phrase alone (`For every integer $k\ge5$ we have $u\ge10$.`). `outer`: how many variables of a scope
were in force before the sentence. They are the outermost ones. `aside`: the letters of the running text that are not in force while the sentence is read, because
the result has introduced them itself. -/
structure Again where
  letters : List Codes := []
  idle : List Codes := []
  outer : Nat := 0
  aside : List Codes := []
  deriving Inhabited, Repr, Lean.ToExpr

/-- A statement of the sentence that is read, under the phrases in front of it: the letters that they introduce, those of them that a noun describes, and the conditions in front of it.
A phrase without a statement (`Let $x\in A$.`) has the letters alone. -/
structure SaidPart where
  front : List Codes := []
  kinds : List Codes := []
  hyps : List Clause := []
  clause : Option Clause := none
  deriving Inhabited, Lean.ToExpr

/-- The letter of an object of which a sentence says that there is one, `c` of `There is a real number $c>0$ with $c^2=2$.`, with the environment and the items
of that sentence, and whether it is read. The letter holds in that sentence alone. -/
structure Existing where
  env : Nat
  items : List Nat := []
  name : Codes
  read : Bool := true
  deriving Inhabited, Repr, Lean.ToExpr

structure St where
  /-- The vocabulary of the article. -/
  vocab : Vocab := {}
  /-- Letters and Greek letters of the formulas of the sentences Leanify did not read so
  far: symbols the article may have introduced in words (`e` is in it when it is not
  only the base of a power). -/
  unreadIds : List Codes := []
  /-- The same, of the sentences of results and proofs, with their environment: they are
  symbols of that result (and of its proof) only. -/
  unreadLocal : List (Nat × Codes) := []
  /-- The letters and symbols of the running text among them, each with the section to whose end it holds: a letter (`Let $F\subseteq E$.`) holds as long as one
  that is read, a symbol to the end of the article (`everySection`). -/
  unreadAt : List (Nat × Codes) := []
  /-- Those that hold in the section of the sentence that is read. -/
  unreadNow : List Codes := []
  /-- The symbols that the sentences which are not read write with an argument or an index (`Natural.appliedSymbols`). -/
  usedUnread : List Codes := []
  /-- The symbols of the vocabulary to which sentences that are not read give a meaning of their own. -/
  ownMeanings : List OwnMeaning := []
  /-- The definitions that a later sentence replaces which is not read (`Let $q=5$.`, and then `Let $q$ be the nice exponent of $G$.`), each with the
  result for which it does (`none`: from there on). -/
  hiddenIn : List (Nat × Option Nat) := []
  /-- The letters of which the sentence says something with `let` or a word like it (`$h$` in `Let $h\ne0$.`). -/
  introduced : List Codes := []
  /-- The letters that the sentence introduces, whatever an earlier one has called so (`Natural.madeNew`): not the `h` of `Let $h\ne0$.` -/
  madeNew : List Codes := []
  /-- The letters of objects of which the sentences read so far say that there are such. -/
  existing : List Existing := []
  /-- Those of them that the sentence which is read may mean (`Compile.existingHere`). -/
  existsNow : List Codes := []
  /-- The letters of the phrases that a sentence denies (`x` of `No real number $x$ satisfies $x^2<0$.` and of `Not every …`), with the environment of that
  sentence: they hold in it alone. -/
  denied : List (Nat × Codes) := []
  /-- The letters of the ranges that end with their statement, `p` of `We have $p\ge2$ for every prime $p$.` and of `Every prime $p>2$ is odd.`, with the environment of the sentence. -/
  closed : List (Nat × Codes × Bind) := []
  /-- The names that the sentence which is read writes only in front of parentheses (`Natural.onlyApplied`): functions, which the text has to introduce
  (`newNumber`). -/
  headOnly : List Codes := []
  /-- The letters that the sentence which is read writes only in a word that a formula has without `\text{…}`, each with this word (`Natural.spelledLetters`): `s` of `$sin x>0$`, with `sin`. -/
  spelled : List (Codes × Codes) := []
  /-- The introductions of the definitions read so far (`For a copula $C$,`), latest first, each with its definitions. -/
  forPrefixes : List (List PTok × List Nat) := []
  /-- The introductions of the definitions of an environment or of the text of a section, latest first, each with it: for a later definition there about the same
  letters (`Natural.objectOfBefore`). -/
  fronts : List (Nat × List PTok) := []
  /-- The object that the latest sentence says a value is attained by. -/
  lastAttained : List PTok := []
  globs : List Glob := []
  values : List Tm := []
  /-- The words among the definitions that say something of objects in a smaller domain (`A positive integer $n$ is called \emph{tame} if $n<10$.`), each with its
  type and the domains of its arguments (`Elab.withDomains`). -/
  wordDoms : List (Nat × Ty × List (Option Tm)) := []
  /-- The sentences that define the words of the article, as findings quote them, each with its definition. -/
  wordSaid : List (Nat × Codes) := []
  /-- The words of the article that are nouns (`A real number $x$ is called a \emph{gem} if …`), by their definitions. -/
  nounDefs : List Nat := []
  claims : List Claim := []
  /-- Noun phrases naming a predicate (a class). -/
  nouns : List (List Codes × Nat) := []
  /-- The nouns that the article defines for objects that a noun of the vocabulary names with
  the variables of the result (`Let $X$ be a set. A subset $A$ of $X$ is called a blob if …`):
  the words of the name and the words of that noun (`subset`). Such a name is read as its
  notion before the noun: `a blob $B$ of $X$` is `a blob subset $B$ of $X$`. With them, the
  complement of the noun in the definition (`of $X$`), which a use without a complement has
  (`Let $B$ be a blob.`: of the `X` in force there). -/
  objNouns : List (List Codes × List Codes × Option (Codes × List MTok)) := []
  /-- The words of the sentence that is being read: a notion of the article that one of them
  names is said with the variables of its result that it was defined with (`implicits`), so
  these are variables that the sentence uses. -/
  sentWords : List Codes := []
  /-- The words and the formulas (`$v$`) of this sentence, in the order of the text: a reading can put them in another one, and give an object a letter. -/
  wrote : List Codes := []
  /-- The letters that this sentence names behind its last `where`: it says there what they are, `a group of order $pq$, where $p$ and $q$ are primes`. -/
  saidBehind : List Codes := []
  /-- The letters of ranges of this sentence that stand behind words that name them and say which object a statement is about (`Compose.rangesBehind`). -/
  rangesBehind : List (Codes × Bool) := []
  /-- The types built from the types of the article (the relations on a type, the maps between
  two, the subsets) at which the entries of the vocabulary for every type are read
  (`Elab.ensureSetOf`). -/
  genericAt : List Ty := []
  /-- Noun phrases naming an operation, e.g. `survival copula`. -/
  ops : List (List Codes × Nat) := []
  /-- Relation phrases, e.g. `supported on the graph`. -/
  preds : List (List Codes × Nat) := []
  /-- The notions of the article with an object before their name (`$k$-smooth`): the words
  of the name and the definition. -/
  prefixed : List (List Codes × Nat) := []
  /-- The verbs that the article defines (`We say that $x$ dominates $y$ if …`): the words as
  after a singular subject (`dominates`, `commutes with`), the words as after `to` (`dominate`),
  and the definition. -/
  verbs : List (List Codes × List (List Codes) × Nat) := []
  /-- Named objects, e.g. `tent map`. -/
  named : List (List Codes × Nat) := []
  /-- Classes by their plural noun, e.g. `bivariate copulas` (for names). -/
  classes : List (List Codes × Nat) := []
  labels : List (Codes × List Nat) := []
  /-- Labels of definitions (cited definitions are always available). -/
  defLabels : List Codes := []
  /-- Extremum of each result environment. -/
  extrema : List (Nat × Extremum) := []
  /-- Citations accumulated in the current proof, and its earlier steps. -/
  proofEnv : Nat := 0
  /-- The number of claims before the result or proof `proofEnv`. -/
  claimsBefore : Nat := 0
  /-- The letters that the result or proof had before the sentence that is read, and those of the running text between which the sentence states a
  relation (`Let $a<b$.`): not the other letters that it takes from the text. -/
  standing : List Codes := []
  /-- The number of definitions before the sentence that is read. -/
  defsBefore : Nat := 0
  /-- The letters in force that this sentence binds anew: a definition that was made with one of them is not about the new letter (`Elab.notHidden`). -/
  again : Again := {}
  /-- The letters at which a result or a proof takes the definitions of the text, with its environment, although it binds them itself: they stand in the phrase
  alone that introduces them (`Again.idle`), which would say nothing otherwise. -/
  takenAt : List (Nat × Codes) := []
  /-- The letters in force that words without a noun do not introduce anew (`Compile.keptLetters`). -/
  kept : List Codes := []
  /-- The letters of the running text that a sentence of a result or proof has bound itself (`There is a real number $x$ with …`), with the environment:
  in the sentences after it, they are not those of the text. And those that a sentence of the text introduces anew which is not read (`textEnv`). -/
  boundIn : List (Nat × Codes) := []
  proofCites : List Nat := []
  proofSteps : List Nat := []
  /-- The most recent subject (for `its`). -/
  subject : Option (Tm × Ty) := none
  /-- The function of the most recent extremum (for `and the minimum V only by X`). -/
  lastExtremum : Option MT := none
  /-- The maps of the most recent sentence about maps (for `the first`, `the second`). -/
  lastMaps : List (Codes × MT) := []
  /-- Binders of the current result that later sentences of the result inherit. -/
  envBinders : List BindInfo := []
  /-- The binders of the present sentence before the noun phrase that is read. -/
  newBinders : List BindInfo := []
  /-- The conditions under which the clause stands that is being read: `$p$ is a prime` for the claim of `If $p$ is a prime and $a$ is an integer, then …`. -/
  under : List Clause := []
  /-- The binders of `envBinders` that a claim opened (`For every $y\ge0$ with $h(y)=1$, …`):
  a later sentence has them only where it names their variable, not because their condition
  is about a variable that it names. -/
  openBinders : List BindInfo := []
  /-- The letters that a reading has made up for objects without one (`Let $H$ be a subgroup of a cyclic group.`), with their environment (`textEnv`
  in the running text): a later sentence that writes such a letter means another object (`St.unwrite`). -/
  madeUp : List (Nat × Codes) := []
  /-- The displays of the sentence at hand whose words join statements (`Flex.joinedDisplays`), by their first and last places. -/
  together : List (Nat × Nat) := []
  /-- The hypotheses of the current result or proof, in order: every later claim of
  their scope is made under them. -/
  envHyps : List Hyp := []
  /-- The types that `addClaim` bound in front of a claim: those that the claim's reading
  reached without their binder among the variables it was read with. -/
  closedKinds : List Nat := []
  /-- Whether the sentence that is read writes a product of three or more factors without
  parentheses (`$X\times Y\times Z$`). -/
  timesChained : Bool := false
  /-- The notations of the article for a symbol between two terms. -/
  symMacros : List SymMacro := []
  /-- The letters that the sentence introduces anew and that a notation in it takes from the text (`Template.owes`): the letter, its kind, what the text says of
  it, and the notation (`Compile.anewEnough`). -/
  asNew : List (Codes × Ty × List Tm × Codes) := []
  /-- A finding about the sentence that is read, found before its reading began. -/
  pendingFinding : Option Codes := none
  /-- The letters the article declares to be integers (`Throughout, $p$ and $q$ denote
  integers.`): wherever one of them is bound, it is an integer. -/
  letters : List Codes := []
  /-- The hypotheses of each result at its end (its proof starts with them). -/
  resultHyps : List (Nat × List Hyp) := []
  /-- The results and proofs in which an assumption has taken the place of another one (`Suppose first that … Suppose now that …`). -/
  manyCases : List Nat := []
  /-- The statement of each result (by environment), for `the statement holds for $E$`
  in its proof: the clauses of its claims, or `none` if they are not claims about the
  variables of the result alone (a clause with binders of its own, a topic). -/
  resultStmts : List (Nat × Option (List Clause)) := []
  /-- The variable of the induction of a proof (`We argue by induction on $n$.`), with
  the environment of the proof. -/
  inductionVar : Option (Nat × Codes) := none
  /-- The sequences bound so far (`x_1,\ldots,x_n`): the name and the first and last
  index, for the definedness of their terms `x_i`. -/
  seqs : List (Codes × MT × MT) := []
  /-- The families that a result binds for the indices of a set (`For every integer $n$ let
  $a_n$ be …`): the result, the name, the letter of the index and the conditions that say
  which numbers are indices, formulas of that letter. Its member `a_k` is defined at the
  indices. -/
  families : List (Nat × Codes × Codes × List MT) := []
  topic : Topic := .none
  /-- The sentence whose words before `, so` its reading leaves out (`Topic.words`). -/
  leftOut : Option Nat := none
  /-- Variables fixed in the running text (`fix $b\in B$`), by section. -/
  fixed : List (Nat × BindInfo) := []
  /-- The letters of `fixed` that are in force where the sentence stands. A set does not bind such a letter unless it says so
  (`patLetters`). -/
  textLetters : List Codes := []
  /-- Definitions made under binders whose symbol does not show their variables
  (`z_-(x)` under `For $b\in B$`): the variables, supplied from the scope at each use. -/
  implicits : List (Nat × List Codes) := []
  /-- The shape of the subject of a notion with such variables (`implicits`): its signature
  as written (`f\colon\mathbb{R}^n\to\mathbb{R}^n`, an `MT.sig`), or the complement of its
  noun (`X` of `a subset $A$ of $X$`). Where the word is said of an object with a shape of
  the same form, the variables are read from it (`Doc.notionParams`). -/
  notionShapes : List (Nat × MT) := []
  /-- The signatures with which noun phrases bound maps (`a map $g\colon Y\to Y$`): the
  environment, the map's name, the domain and the codomain as written (`Doc.objShape`). -/
  objSigs : List (Nat × Codes × MT × MT) := []
  /-- The noun phrases with several parts that bound objects (`a path $P$ in $G$ from $u$ to $w$`): the
  environment, the object's name and the parts, each with its preposition (`Doc.chunksShape`). -/
  objParts : List (Nat × Codes × MT) := []
  /-- The parameters of a definition made among the variables of a result or proof
  (implicit ones, then its arguments), with their domains: the hypotheses in force that
  speak about them become part of the domain of the last (`Compile.defsUnderHyps`). -/
  telescopes : List (Nat × List BindInfo) := []
  /-- Notions defined by the article (`We call a copula $C$ NAME (ABBR) if …`): the
  phrases that name them (the name and the abbreviation) and the predicate. -/
  notions : List (List Codes × Nat) := []
  /-- The subject of the latest notion definition (for `Similarly, $C$ is called …`). -/
  notionSubject : Option BindInfo := none
  /-- The latest notion of one object that a sentence has defined: the environment, the sentence, the letter of the object, the name, and whether it is a
  noun (for `If, in addition, $x>0$, then $x$ is called …`). -/
  lastNotion : Option (Nat × Nat × Codes × List Codes × Bool) := none
  /-- The sentences that define a word of the article (`We call $x$ \emph{small} if $x<1$.`), each with its environment, the letters that it names and those with which they are
  described. As behind a claim, `Let $x$ be a real number.` introduces such a letter anew behind it (`Compile.usedSince`). -/
  wordsAt : List (Nat × Nat × List Codes) := []
  /-- The sentences that define a function or a family by a formula (`Set $f(n)\coloneqq3n+1$.`, `Set $a_n\coloneqq3n+1$.`), each with its environment and the letters in force that are its
  arguments: in a definition, `Let $n$ be an even integer.` introduces such a letter anew behind it (`Compile.argumentSince`). -/
  argsAt : List (Nat × Nat × List Codes) := []
  /-- The sentence that is read has such words, and is neither of a result nor of a proof. -/
  addsNotion : Bool := false
  /-- Definitions local to an environment (made inside a result or a proof): the
  definition and the environment. They are visible there and in its proof. -/
  locals : List (Nat × Nat) := []
  /-- The other definitions made inside a result or a proof (`Let $S=\{1,2\}$.`), with its environment: symbols of the article until a later
  sentence gives their letter another meaning; from there on they are local to that result. -/
  resultConsts : List (Nat × Nat) := []
  /-- The variables of each result at its end (its proof starts with them). -/
  resultBinders : List (Nat × List BindInfo) := []
  /-- The domain of the map that the noun phrase being read binds by a signature
(`$\varphi\colon G\to H$`), as a predicate stated where the variable is bound: what a noun or
adjective of maps that is meant on a domain (`homomorphism`, `injective`) is about. -/
  sigDom : Option Tm := none
  /-- The codomain of that signature, likewise. -/
  sigCod : Option Tm := none
  /-- The domain a noun phrase starts with, before any signature (the subject's, in `$\varphi$
  is a homomorphism`). -/
  sigDomPreset : Option Tm := none
  sigCodPreset : Option Tm := none
  /-- The type of the subject of which a noun phrase is said (`$f$ is a homomorphism`), while
  that noun phrase is read: among several nouns with its words, the one of this type. -/
  subjTyPreset : Option Ty := none
  /-- The infinite sequences bound by a noun of sequences (`Let $(a_n)$ be a sequence of real
  numbers`): the environment and the name; `a_n` is the term at `n`, and `(a_n)` with an index
  that nothing binds is the sequence. -/
  infSeqs : List (Nat × Codes) := []
  /-- The letters that a noun phrase introduces as polynomials, with their environment: `nonzero` and `nonconstant` are said of them as of
  polynomials. -/
  polys : List (Nat × Codes) := []
  /-- The letters for real functions that the text gives on the natural numbers (`a probability distribution $p$ on $\mathbb{N}_0$`, `the Poisson
  distribution`), with their environment: words about them are sums over `ℕ₀`, and the words about densities, which are integrals, are not said of them. -/
  laws : List (Nat × Codes) := []
  /-- The definitions of functions whose formula does not say simply for which arguments it is meant (`F(x)=\int_0^xf(t)\,dt` with `f` on a smaller
  set than the line, and no range for `x`). -/
  openDoms : List Nat := []
  /-- The definitions of functions with an argument for which the text gives no range (`h(x)=\sqrt x`): the set on which such a function is defined comes from its formula. -/
  formulaDoms : List Nat := []
  /-- The codomains of the functions that the text defines with a signature, `Define $f\colon A\to B$ by …`, where `B` is less than the whole type: the number of
  the definition and how many arguments come before the one of the function (an index of a family) (`Doc.definedCodomain`). -/
  codomains : List (Nat × Nat × Tm) := []
  /-- A noun of sequences was read in the current noun phrase. -/
  pendingSeq : Bool := false
  /-- The objects bound by a noun with a complement (`Let $H$ be a subgroup of $G$`): the
  environment, the name and the complement as written. An adjective of the object that the
  vocabulary has relative to a structure (`normal in $G$`) is said relative to it (`$H$ is
  normal`). -/
  complements : List (Nat × Codes × List MTok) := []
  /-- Where the text puts its sets and elements, by the environment and the letter: words that are meant in a part of a structure (`the complement of $A$`
  after `Let $A\subseteq\mathbb{N}$.`) are not read of the whole. -/
  origins : List (Nat × Codes × Origin) := []
  /-- The same for the sets that the article defines (`Let $A=\{x\in D:…\}$.`), by the index of the definition. -/
  setOrigins : List (Nat × Origin) := []
  /-- Where the text has put the subject of which a noun phrase is said, while that noun phrase is read. -/
  subjPart : Option Origin := none
  /-- The subsets that a noun introduces as an ideal or as another part of a ring that its operations keep (`an ideal $I$ of $R$`): the environment, the letter
  and the noun. Their product is no set of products (`Elab.idealProduct`). -/
  ringParts : List (Nat × Codes × Codes) := []
  /-- The type of whose noun phrase a condition is read (`a field with $1+1=0$`): numerals alone in the condition are its elements (`Elab.typedNumerals`). -/
  numeralsOf : Option Nat := none
  /-- The triangles bound by `Let $ABC$ be a triangle.`: the environment and the names of the
  vertices; `\angle A` is the angle of the triangle at `A`. -/
  triangles : List (Nat × List Codes) := []
  /-- The domains of the maps bound by a signature: the environment, the map's name and the
  domain as written (read again where a sentence says that the map is injective). -/
  sigDoms : List (Nat × Codes × MT × MT) := []
  /-- The domains of the functions of several numbers bound by a signature (`$f\colon[0,1]\times[0,2]\to\mathbb{R}$`), as written. -/
  argDoms : List (Nat × Codes × MT) := []
  /-- The lists `x_1,\ldots,x_n` that the running text has bound, with their ends, by the environment of its section
  (`textEnv`). -/
  textSeqs : List (Nat × Codes × MT × MT) := []
  /-- The letters that the sentence binds in the running text. -/
  fixedNow : List Codes := []
  /-- The letters that the sentence binds again: what the running text has said of them before is not said of the new ones. -/
  rebound : List Codes := []
  /-- The letters of the result that the domain of a function names (`a` and `b` of `f\colon[a,b]\to\mathbb{R}`) and that the claim has not
  among its variables: the claim is read again with them. -/
  needed : List Codes := []
  /-- The notations of the article for words of the vocabulary about a function on the whole line (`$\\|f\\|$ for the supremum norm of
  $f$`), with the field and the words: a function that is defined on a smaller set only is no argument of them (`wholeLineArgs`), and words about
  distributions have theirs (`rightKind`). -/
  wholeNotions : List (Codes × Codes × Phrase) := []
  /-- The environment of the current sentence, and the result its proof proves. -/
  curEnv : Nat := 0
  curProved : Option Nat := none
  /-- The environments of the proofs, by the label of the result they prove. -/
  proofEnvs : List (Codes × Nat) := []
  /-- The environments of the labelled results. -/
  resultEnvs : List (Codes × Nat) := []
  /-- Environments whose local definitions are visible in another one (`we use the
  kernel $F$ from the proof of Theorem~\ref{l}`): the environment, and the one it uses. -/
  imports : List (Nat × Nat) := []
  /-- The environment of the definitions of the current sentence only (`… for $F(x)=e$`). -/
  sentEnv : Option Nat := none
  /-- The definitions made by `… for $F(x)=e$`: a later one of the same symbol replaces it. -/
  forGlobs : List Nat := []
  /-- The binders and the formula of the inequality that a clause states for every point of a domain (`recordBounds`), while its claim is read. -/
  lastIneq : Option (List BindInfo × MT) := none
  /-- The formulas with an inequality that the statements of the last sentence have, and the number of this sentence. -/
  ineqs : Nat × List MT := (0, [])
  /-- The same as `lastIneq` for the inequalities of a clause about every element of a domain. -/
  lastBounds : Option (List BindInfo × List MT) := none
  /-- The last claim, for `The constant is sharp.` and `Equality holds if and only if $x=0$.`. -/
  lastClaim : Option LastClaim := none
  /-- The last claim of the result before this place, with its environment: its proof, a remark and the running text directly after it may speak of it
  (`Compile.enterRecords`). -/
  lastResult : Nat × Option LastClaim := (0, none)
  /-- The words by which the sentences have called their letters, with the environment (`a polynomial of degree $n$`, `Natural.called`): a noun before such a letter
  that the vocabulary does not know says nothing new (`the degree $n$`, `Compile.nounTm`). -/
  called : List (Nat × Codes × List Codes) := []
  /-- The notations of the article, in order. -/
  templates : List Template := []
  /-- The article's conventions for words (`Throughout, increasing means
  non-decreasing.`): the words, and the words they stand for. -/
  wordAliases : List (List Codes × List Tok) := []
  /-- The nouns of the article for tuples of objects, the latest first. -/
  tupleNouns : List TupleNoun := []
  /-- The displays of the article that have a label, each with its tokens (without the label
  and the final punctuation), the latest first: a later sentence may state one again by
  its reference (`Suppose that \eqref{l} holds.`). -/
  displays : List (Codes × List PTok) := []
  /-- The generic constants the article declares (`Throughout, $C$ and $C_m$ denote
  positive constants.`), the latest last. -/
  genericConsts : List GenericConst := []
  /-- The names of the variables of the functions of several variables the article
  defines (`f(x,y)\coloneqq …`), by definition: `\partial_x f` is the derivative in
  the argument named `x`. -/
  params : List (Nat × List Codes) := []
  /-- The fields of the article and of the current result, by name (the latest first). -/
  fields : List (Codes × FieldInfo) := []
  /-- Names that state their dependence (`Q(\nu)` for the `Q` of `there is $Q=Q(\nu)$`),
  and the symbols they stand for, while the clause of their existence is read. -/
  aliases : List (Codes × List Codes × MT) := []
  /-- The value of a function, named by the function's own letter (`a copula $C$ with
  maximal correlation $R=R(C)$`): the environment in which it was stated, the letter, and
  the arguments. In that result and its proof, `R` alone is `R(C)`. -/
  abbrevs : List (Nat × Codes × List Codes) := []
  /-- While the members of a class are described (`the class of functions $f:[0,1]\to
  \mathbb{R}$ with $\int_0^1 f(x)\,dx=0$`): a condition holds of an object when it is
  meaningful for the object and true. The class has the functions that are integrable
  and have integral zero; it does not ask that every function be integrable. -/
  strongConds : Bool := false
  /-- A function variable whose signature gives a class of the article as its domain
  (`a function $A:\mathcal C\to\mathbb{R}$`): the environment in which it was bound, its
  name, and the class. Its value at an argument is meaningful for the members of the
  class. -/
  varDoms : List (Nat × Codes × Tm) := []
  /-- A random pair of a result (`Let $Y$ be an integrable random variable with continuous
  distribution function $F$, and let $Z$ be uniformly distributed on $[0,1]$`): the
  environment in which it was introduced, the letters of the two random variables and of
  the distribution function of the first, and whether the first is integrable and its
  distribution function continuous. Its joint law is the variable `\\mathbb{P}` of the result. -/
  randomPair : Option (Nat × Codes × Option Codes × Option Codes × Bool × Bool) := none
  /-- The types that the article binds (`Let $G$ be a group.`): the letter and the classes
  of each, in the order in which they were first bound; `Ty.tvar n` is the `n`-th. A letter
  that is bound again with the same classes is the same type (every result may begin with
  `Let $G$ be a group`). The entries of the vocabulary written for every type are read at
  each of them (`Vocab.instancesAt`). -/
  tyVars : List (Codes × List Ty) := []
  /-- The properties that the binder in force of such a type states of it (`Let $R$ be an
  integral domain`: `IsDomain R`), by the number of the type: hypotheses of what follows,
  which a property that needs them may use (`$R$ is a valuation ring`). -/
  tyProps : List (Nat × List Ty) := []
  /-- The pairs of types between which the article has read a map (`$f\colon X\to Y$`: `X`
  and `Y`; a map into the numbers: `X` and `ℝ`), each with the number of types bound when
  its first map was read, in the order in which they were read. The entries of the
  vocabulary about maps are read between the types of a pair from then on. -/
  tyMaps : List (Nat × Ty × Ty) := []
  /-- The letters of the results and proofs, with the words that introduced them: what a later sentence with a condition of its own takes over
  (`Compile.renewals`). -/
  opened : List Opened := []
  /-- The conditions of the claims so far about letters bound before them. -/
  said : List Said := []
  /-- The sentences of a result or a proof to whose conditions `If, in addition, …` adds one. -/
  lastConds : List (Nat × List Nat) := []
  /-- The letters that a result introduced more than once, each with what the older one was, if that is a number: its proof has such a letter
  only as that number. -/
  renewed : List (Nat × Codes × Option BindInfo) := []
  /-- The sentence that is read adds its condition to those before it (`If, in addition, $x<1$, …`). -/
  additive : Bool := false
  /-- How the words of the sentence that is read introduce its letters. -/
  lead : Lead := .other
  /-- The results and proofs with a sentence that is not read. -/
  unreadIn : List Nat := []
  /-- The sentences of proofs that say in words how the proof goes on (`Letting $\varepsilon\to0$ gives the claim.`), and announce no cases. -/
  organized : List Nat := []
  /-- The index letters that a set of the sentence uses as real numbers (`Elab.realLetters`). -/
  realLetters : List Codes := []
  /-- The letters that the claims of the earlier sentences of the result introduced (`For every integer $n>2$, …`): a later phrase in the plural
  can introduce them anew (`for all integers $m<n$`, `Compile.pluralIn`). -/
  loose : List Codes := []
  /-- The sequences and families that a sentence introduces by their terms, `(a_n)`, `(a_n)_{n\ge1}`: the environment, the letter of the sequence,
  the letter of its index and the number of its first term (`Compile.generalTerms`). -/
  seqIndex : List (Nat × Codes × Codes × Nat) := []
  /-- The index letters of the assumptions about a general term (`Suppose that $a_n>0$.`), with their environment. -/
  assumedTerms : List (Nat × Codes) := []
  /-- The results and proofs with a formula that says one of two things (`$x=\pm1$`). -/
  signedIn : List Nat := []
  /-- The letters that a range at the end of the sentence introduces and that stand before it (`a` and `b` of `Every function $f$ on $[a,b]$ is bounded for
  all $a<b$.`, `Compile.usedTwice`): the words before the range do not introduce them. -/
  ranged : List Codes := []
  /-- The letters that a phrase of the sentence introduces and that are a constant elsewhere (`e`, `i`, `\pi`, a symbol of the vocabulary): in
  `Every element $\pi$ of $A$ is positive, and hence $\pi>-1$.` the second `\pi` is no number. -/
  anew : List Codes := []
  /-- The ranges that the sentence binds behind `all`, `every`, `each` or `any` with a bound alone (`for all $n\ge1$`): the letters, the range, and the
  formula. -/
  quantified : List (List Codes × MT × List MTok) := []
  /-- The letters that stand behind `all`, `every`, `each`, `any` or `no` in the sentence, with a bound, a set, or alone (`for all $n\ge1$`, `every $x\in A$`). -/
  everyOf : List Codes := []
  /-- The sentence begins with `now` or `next` and a `Let` (`Now let $x<0$.`): another case (`Compile.otherCase`). -/
  another : Bool := false
  /-- The assumptions about letters that a later sentence has introduced anew, each as it has been read, with its letters and their types
  (`Clause.known`). -/
  readBefore : List (List (Codes × Ty) × Tm) := []
  /-- The letters that the sentence binds behind `all`, `every`, `each` or `any` with a bound or a set (`for every $c>0$`), and its environment. -/
  rangedHere : Nat × List Codes := (0, [])
  /-- Those of the sentence before it in the same result or proof. -/
  rangedBefore : List Codes := []
  /-- The letters of which a condition of the sentence states a bound or a set (`If $a<b$ and $c>0$, …`), and its environment. -/
  condHere : Nat × List Codes := (0, [])
  /-- Those of the sentence before it in the same result or proof. -/
  condBefore : List Codes := []
  /-- The letters that each `Let` has introduced, with its environment and its sentence, the newest first (`Let $n$ be an integer and let $k$ be an integer such
  that $n=2k$.` has two). -/
  letGroups : List (Nat × Nat × List Codes) := []
  /-- The letters that the sentence names, without those that it binds behind `all` or `every`. -/
  written : List Codes := []
  /-- The assumptions of a result (`Suppose that $n=2k$.`) about a letter that a later `Let` has introduced anew and about another one that is still in
  force: the places in `readBefore`, with the letter. -/
  halfEnded : List (Nat × Codes) := []
  /-- The letters in force in the current result that only the running text has introduced, and that no sentence of the result itself names. -/
  ofText : List Codes := []
  /-- The first own sentence of the current result, behind those of the running text that it states (`Standing`). -/
  ownFrom : Nat := 0
  /-- The letters that ended with another one, with which they were described, and which a later sentence introduces anew: the environment, the letter and the
  other one. -/
  dropped : List (Nat × Codes × Codes) := []
  /-- The letters that one phrase has introduced together, with a condition on both that is written with the second one: `a` and `b` of `Let $a$ and $b$ be real numbers with $a<b$.`, each pair with its
  environment (that of all sections for the running text). A `Let` that introduces `b` anew leaves nothing of this condition to the `a`: they end together. -/
  tied : List (Nat × Codes × Codes) := []
  /-- The letters of which the running text assumes something in a sentence that is not read, with the environment of the text. -/
  assumedOf : List (Nat × Codes) := []
  /-- The items of lists that the current sentence is in, the innermost first, each with what held in front of it. -/
  itemStates : List ItemState := []
  /-- The items that have ended, the latest first, each with what held at its end. -/
  itemEnds : List ItemState := []
  /-- The letters that a phrase in front of a claim has introduced anew (`For every real number $x$ we have …`) where something is assumed of the older one:
  the result, the letter and the sentence. A later sentence that writes the letter does not say which of the two it means. -/
  ambiguous : List (Nat × Codes × Nat) := []
  /-- The letters that nothing introduces and that a reading took for real numbers, with their environment (`loneNumbers`). -/
  numbersMade : List (Nat × Codes) := []
  /-- The letters that only the words of a condition introduce (`If $a$ is a multiple of $b$, …`), with their environment (`realByText`). -/
  wordNumbers : List (Nat × Codes) := []
  /-- The letters that only an assumption of a result names, in an argument of a function (`x` in `Suppose that $f(x)>0$.`), with the environment and
  the other letters of the assumption (`Compile.openArgument`). -/
  openArguments : List (Nat × Codes × List Codes) := []
  /-- The assumptions and the parts of the current result or proof that have not ended, the latest first. -/
  frames : List Frame := []
  /-- What the words of the sentence that is read say of the assumptions before it. -/
  turn : Turn := {}
  /-- What they say of the parts of the proof. -/
  place : Place := {}
  /-- The latest sentence that states a contradiction, with its environment. -/
  refutedAt : Option (Nat × Nat) := none
  /-- The contradictions under conditions of their own of which no later sentence has said what they show (`Compile.concludeIn`). -/
  absurdIf : List AbsurdCase := []
  /-- The letters of the current result whose assumption has ended (`Suppose that $x\in A$. … Suppose now that $y\in B$.`). -/
  ended : List Codes := []
  /-- The sequences with first values (`Let $a_0=1$ and $a_n=2a_{n-1}$ for $n\ge1$.`): the definition, the indices of its first values, and the range of
  the index in its step or its formula (`Compile.recDef`). -/
  sequences : List (Nat × List Nat × Option Tm) := []
  /-- The letters of a result that stay bound as the index of a family which it defines (`n` after `For $n\ge1$ let $a_n=\frac1n$.`, `Compile.keepIndex`), with the
  environment and the definition: they mean every index of the family. -/
  ofDefs : List (Nat × Codes × Nat) := []
  /-- The letters of the sentence that is read that nothing introduces and that its reading takes for real numbers (`Elab.elementType`). -/
  lettersMade : List Codes := []
  /-- The letters of the sentence that is read of which no word says what they are, those of an index too (`Elab.noteUnsaid`): `$a$` in `If $a<b$, …`. -/
  unsaid : List Codes := []
  /-- The arguments of the function that the sentence defines of which no word says what they are, `$P$` and `$Q$` in `Let $\delta(P,Q)$ be the distance between $P$ and $Q$.` The definition
  takes them for real numbers, and that is no reason to choose among the meanings of its words (`Compile.theMeaningBy`). -/
  argsOpen : List Codes := []
  /-- Such letters that a set of numerals or a map without a domain gives (`If $x\in\{0,1\}$, …`, `$x\mapsto2x$ is injective`), see `openType`. -/
  lettersOpen : List Codes := []
  /-- In the second reading of a sentence with such letters (`Compile.openLetters`): a type of the article or that of the elements of a structure of the
  vocabulary, its name, and the letters that are its elements. -/
  asElements : Option (Ty × Codes × List Codes) := none
  /-- The letters that this second reading has taken for elements. -/
  elementsMade : List Codes := []
  /-- The letters of a result for which its sentences give two ranges, that of a definition and another one (`Let $n\ge0$ be an integer. Let $a_n=\frac1n$ for
  $n\ge5$.`, `Compile.keepIndex`, `Compile.fitIndices`), with the environment and the claim that did it (`noSentence`: a definition did): a later claim about such a
  letter alone says itself which one it means. -/
  twofold : List (Nat × Codes × Nat) := []
  /-- The letters that the phrases of the sentence introduce, `n` of `for all $n\ge m$` (`Natural.phraseLetters`). -/
  phrased : List Codes := []
  /-- The letters of the forms in a result, with the environment: `n` of `a real number of the form $n^2$` is bound there alone (`Compile.notOfPhrase`). -/
  ofForms : List (Nat × Codes) := []
  /-- The statements of the sentence that is read (`Compile.notForItself`). -/
  saidParts : List SaidPart := []
  /-- What the ranges in the assumptions so far are about, the latest first: a later sentence that gives such a letter another meaning (`Let $x$ be an integer.`) does not change it. -/
  settled : List Settled := []
  /-- Whether an assumption is read for the first time (`Compile.checkHyp`). -/
  assuming : Bool := false
  deriving Inhabited, Lean.ToExpr

/-- The number of the first term of the sequence `x`: `1` after `Let $(x_n)_{n\ge1}$ be a sequence`, `0` where the text does not say it. -/
def St.firstIndex (st : St) (x : Codes) : Nat :=
  ((st.seqIndex.find? fun (e, k, _, _) => k == x && (e == st.curEnv || st.curProved == some e)).map (·.2.2.2)).getD 0

/-- The letter that the text has given the index of the sequence `x`: `n` after `Let $(x_n)$ be a sequence`. -/
def St.indexOf (st : St) (x : Codes) : Option Codes :=
  (st.seqIndex.find? fun (e, k, _, _) => k == x && (e == st.curEnv || st.curProved == some e)).map (·.2.2.1)

/-- The state in which a reading takes `v` for a real number that nothing introduces. -/
def St.makeNumber (st : St) (v : Codes) : St := { st with numbersMade := (st.curEnv, v) :: st.numbersMade }

/-- Whether a sentence that is not read may have introduced the letter `n` (`unreadIds`, `unreadLocal`). -/
def St.unreadName (st : St) (n : Codes) : Bool :=
  st.unreadIds.contains n || st.unreadLocal.any fun (e, m) => m == n && (e == st.curEnv || st.curProved == some e)

/-- Whether the letter `n` is that of an object of which an earlier sentence says that there is one (`existsNow`), and this sentence does not introduce it
(`madeNew`). -/
def St.ofExisting (st : St) (n : Codes) : Bool := st.existsNow.contains n && !st.madeNew.contains n

/-- Whether the letter `n` is one that a sentence which is not read may have introduced, or that of an object of which an earlier sentence says that there is
one (`ofExisting`): it is then no new letter here, unless this sentence introduces it. -/
def St.unreadHere (st : St) (n : Codes) : Bool :=
  (st.unreadName n && !(st.introduced.contains n && st.madeNew.contains n)) || st.ofExisting n

/-- Whether the sentence means such a letter `n` where it names it with a relation alone: `Suppose that $n<1$.`, `for $n>1$`, `Let $n<1$.` -/
def St.takesUp (st : St) (n : Codes) : Bool := !st.madeNew.contains n && (st.existsNow.contains n || st.unreadNow.contains n ||
  st.unreadLocal.any fun (e, m) => m == n && (e == st.curEnv || st.curProved == some e))

/-- Whether what holds in the result `e` (`none`: everywhere) holds in the sentence that is read: in the result, and in its proof. -/
def St.holdsIn (st : St) (e : Option Nat) : Bool := match e with
  | none => true
  | some e => e == st.curEnv || st.curProved == some e

/-- What a sentence that is not read says of the symbol `key` of the vocabulary. -/
def St.ownMeaning? (st : St) (key : Codes) : Option OwnMeaning :=
  if st.ownMeanings.isEmpty then none else st.ownMeanings.find? fun o => o.key == key && st.holdsIn o.env

/-- Whether a sentence that is not read has introduced the symbol `n`, which has a standard meaning (`\pi`, `\Gamma`, Euler's `e`): that meaning is
not used then, whatever this sentence introduces. Also after `There is a convex function $\Gamma$ with …`, for the sentences behind it. -/
def St.unreadMeaning (st : St) (n : Codes) : Bool :=
  st.unreadIds.contains n || (st.unreadLocal.any fun (e, m) => m == n && (e == st.curEnv || st.curProved == some e)) || (st.ownMeaning? n).isSome || st.ofExisting n

abbrev M := ExceptT Err (StateM St)

def fail {α : Type} (code : Nat) (detail : Codes := []) : M α := throw ⟨code, detail⟩

/-- The message about a symbol of the vocabulary that a sentence which is not read gives a meaning of its own. (`\ln` and `\log` are one function: a sentence
about the one is a sentence about the other.) -/
def OwnMeaning.message (o : OwnMeaning) : Codes :=
  w!"a sentence that is not read says what " ++ o.shown ++ w!" means in this article (`" ++ o.said ++
    (if o.key == w!"\\log" || o.key == w!"\\ln" then w!"`), so the usual meaning of $\\log$ and $\\ln$, two signs for one function, is not used here: "
     else w!"`), so its usual meaning is not used here: ") ++ w!"say it in words that are read, or use another symbol"

/-- A symbol or a notation of the vocabulary has its usual meaning where no sentence of the article gives it another one that is not read. The notations are
named as in `Marks.headKeys`: `|x|`, `|A|` and `|v|` for bars around a number, a set and another object, `^{-1}` for the inverse of a function. -/
def usualMeaning (key : Codes) : M Unit := do
  if let some o := (← get).ownMeaning? key then fail E.finding o.message

/-- A symbol of the vocabulary has its standard meaning (`\pi`, `\Gamma`, `\sin`, `\mathbb{N}`, Euler's `e`) where nothing in the article says what it is:
not after a sentence that introduces it and is not read (`Let $\pi$ be the canonical projection.`), and not in a sentence with a phrase that
introduces it (`every element $\pi$ of $A$`). -/
def standardMeaning (n : Codes) : M Unit := do
  usualMeaning n
  if (← get).unreadMeaning n || (← get).anew.contains n then fail E.undefined n

def liftO {α : Type} (o : Option α) (code : Nat) (detail : Codes := []) : M α :=
  match o with | some a => pure a | none => fail code detail

namespace Elab

def interval (lo hi : Tm) (x : Tm) : Tm := .and (.le lo x) (.le x hi)

/-- Membership in an interval with open or closed ends. -/
def intervalTm (lo hi : Tm) (lopen ropen : Bool) (x : Tm) : Tm :=
  .and (if lopen then .lt lo x else .le lo x) (if ropen then .lt x hi else .le x hi)

/-- `\infty` as the upper end of an interval, `-\infty` as its lower end. -/
def isInfty (upper : Bool) : MT → Bool
  | .id n => upper && n == w!"\\infty"
  | .neg (.id n) => !upper && n == w!"\\infty"
  | _ => false

/-- Membership in an interval whose ends may be infinite (`(0,\infty)`): an
infinite end, `none`, imposes no condition. -/
def rayTm (lo hi : Option Tm) (lopen ropen : Bool) (x : Tm) : Tm :=
  match lo, hi with
  | some l, some h => intervalTm l h lopen ropen x
  | some l, none => if lopen then .lt l x else .le l x
  | none, some h => if ropen then .lt x h else .le x h
  | none, none => .tt

/-- The key of a symbol: `x`, or a constant with a subscript (`d_0`, `g_*`,
`\Delta_0`), whose key is the whole symbol. -/
def symKey : MT → Option Codes
  | .id k => some k
  | .hat (.id k) => some ([92] ++ w!"hat{" ++ k ++ [125])
  | .sub (.id k) (.num n) => some (k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)
  | .sub (.id k) (.id i) => some (k ++ [95] ++ i)
  | .sub (.id k) (.tuple xs) => do
    let ns ← xs.mapM fun x => match x with | .id n => some n | _ => none
    some (k ++ [95, 123] ++ (ns.intersperse [44]).flatten ++ [125])
  -- a name with a star or a numeral as superscript (`\tau^*`, `\Phi^2`): see `decorKey`
  | .sup (.id k) (.id [42]) => some (k ++ [94, 42])
  | .sup (.id k) (.num n) => some (k ++ [94] ++ (Nat.toDigits 10 n).map Char.toNat)
  | _ => none

/-- The accent of a name such as `\overline{z}` and its letter, where the accent is one of `ps`. The letter may be a token of its own (`Math.cmdKey`): `z_1` of `\overline{z_1}`,
`z'` of `\overline{z'}`. -/
def accentOf (ps : List Codes) (n : Codes) : Option (Codes × Codes) := ps.findSome? fun p =>
  if n.take (p.length + 1) == p ++ [123] && n.getLast? == some 125 then
    some (p, match (n.drop (p.length + 1)).dropLast with | 92 :: m => Math.cmdKey m | v => v) else none

/-- Is `key` a letter with a numeral as superscript (`\Phi^2`)? Then its letter. A symbol
may have such a name only while the letter alone names nothing: `\Phi^2` is then never a
square. -/
def powerName (key : Codes) : Option Codes :=
  let digits := (key.reverse.takeWhile fun c => 48 ≤ c && c ≤ 57)
  let rest := key.reverse.drop digits.length
  match rest with
  | 94 :: base => if digits.isEmpty || base.isEmpty then none else some base.reverse
  | _ => none

/-- The identifiers of a formula (in order of occurrence). -/
def mtIds : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m =>
    match m with
    | .id n => if n == [42] then [] else [n]
    | .sub (.id k) (.num n) => [k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat]
    | .sub (.id k) (.id [42]) => [k ++ [95, 42]]
    | .sub (.id k) (.tuple xs) => match symKey (.sub (.id k) (.tuple xs)) with
      | some key => [key]
      | none => [k]
    | .tuple xs | .conj xs | .minm xs | .maxm xs => xs.flatMap (mtIds f)
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => mtIds f x ++ mtIds f y
    -- `\hat x` is the name `\hat{x}`, or `\widehat` applied to `x`
    | .hat (.id k) => [[92] ++ w!"hat{" ++ k ++ [125], k]
    | .neg x | .abs x | .hat x => mtIds f x
    | .sub b i => mtIds f b ++ mtIds f i
    | .sup b e => mtIds f b ++ mtIds f e
    | .app h as => mtIds f h ++ as.flatMap (mtIds f)
    | _ => []

def singular (w : Codes) : Codes :=
  match w.reverse with
  | 115 :: r => r.reverse
  | _ => w

/-- Is definition `i` visible here? A definition local to an environment is visible in
that environment and in the proof of the result it belongs to. One that a later sentence replaces which is not read is not visible after it (`hiddenIn`). -/
def visibleIn (st : St) (i : Nat) : Bool :=
  if !st.hiddenIn.isEmpty && st.hiddenIn.any (fun (j, e) => j == i && st.holdsIn e) then false else
  match st.locals.lookup i with
  | some e => e == st.curEnv || st.curProved == some e || st.sentEnv == some e ||
    st.imports.contains (st.curEnv, e)
  | none => true

/-- The type of the objects that a word of the article is said of: the last argument of its definition. `none`: it is said of a type (`A ring is called neat if …`). -/
def _root_.Leanify.St.saidOf (st : St) (i : Nat) : Option Ty :=
  let rec last : Ty → Option Ty
    | .fn a .prop => some a
    | .fn _ b => last b
    | _ => none
  (st.globs[i]?).bind fun g => last g.ty

/-- Whether two types are the same, up to the types that the article binds. -/
def sameShape : Ty → Ty → Bool
  | .tvar _, .tvar _ | .kind _, .kind _ => true
  | .fn a b, .fn c d | .tapp a b, .tapp c d => sameShape a c && sameShape b d
  | a, b => a == b

/-- Whether the word `i` is said of objects of the type `t`. A type of the article is also the set of its elements. -/
def _root_.Leanify.St.isAbout (st : St) (i : Nat) (t : Ty) : Bool := match st.saidOf i with
  | some a => sameShape a t
  | none => match t with | .fn (.tvar _) .prop => true | _ => false

/-- Whether two words of the article can be said of one object. -/
def _root_.Leanify.St.alike (st : St) (i j : Nat) : Bool := match st.saidOf i, st.saidOf j with
  | none, none => true
  | some a, _ => st.isAbout j a
  | none, some b => st.isAbout i b

/-- The definition of the words `name` for objects of the type `t`: the article may define them for objects of several types (`Compile.notTwice`). If none is about
such objects, the first. -/
def _root_.Leanify.St.notionOn (st : St) (name : List Codes) (t : Ty) : Option Nat :=
  let all := (st.notions.filter (·.1 == name)).map (·.2)
  (all.find? (st.isAbout · t)).orElse fun _ => all.head?

/-- Whether two definitions have the same type, domain and value, up to the types that the article binds. -/
def _root_.Leanify.St.sameMeaning (st : St) (i j : Nat) : Bool :=
  i == j || match st.globs[i]?, st.globs[j]?, st.values[i]?, st.values[j]? with
  | some g, some h, some v, some w =>
    let tvs := Tm.defTvars st.values
    let σ := (tvs.getD j []).zip ((tvs.getD i []).map Ty.tvar)
    let classes (n : Nat) : List Ty := ((st.tyVars[n]?).map (·.2)).getD []
    (tvs.getD i []).length == (tvs.getD j []).length && h.ty.substTvars σ == g.ty && Tm.atTypes tvs σ w == v &&
      h.doms.map (·.map (Tm.atTypes tvs σ)) == g.doms &&
      ((tvs.getD i []).zip (tvs.getD j [])).all fun (n, m) => (classes m).map (Ty.substTvars σ) == classes n
  | _, _, _, _ => false

/-- Whether a visible definition names `key`. -/
def _root_.Leanify.St.defines (st : St) (key : Codes) : Bool := st.globs.zipIdx.any fun (g, i) => g.key == key && visibleIn st i

/-- The type of the visible definition named `key`. -/
def _root_.Leanify.St.definedType (st : St) (key : Codes) : Option Ty :=
  (st.globs.zipIdx.find? fun (g, i) => g.key == key && visibleIn st i).map (·.1.ty)

/-- The visible definition named `key`. A symbol may name a constant and, written with a
subscript, a family (`M`, and `M_r` for `r\in[0,1]`): the printed use says which one is
meant, and `fam` is that. Where the symbol has one definition only, it is that one, unless a sentence that is not read introduces the symbol without a
subscript. -/
def lookupGlobAs (fam : Bool) (key : Codes) : M (Option (Nat × Glob)) := do
  let st ← get
  -- (the latest of the kind, and the latest of the other kind)
  let rec find : Nat → List Glob → Option (Nat × Glob) × Option (Nat × Glob)
    | _, [] => (none, none)
    | i, g :: gs =>
      let (same, other) := find (i + 1) gs
      if g.key == key && !key.isEmpty && visibleIn st i then
        if g.family == fam then (same <|> some (i, g), other) else (same, other <|> some (i, g))
      else (same, other)
  let (same, other) := find 0 st.globs
  pure (same <|> (if !fam && other.isSome && st.unreadMeaning key then none else other))

/-- The definition that the symbol `key`, written without a subscript, names. -/
def lookupGlob (key : Codes) : M (Option (Nat × Glob)) := lookupGlobAs false key

/-- The definition that the symbol `key` names where it carries a subscript: the family. -/
def lookupFam (key : Codes) : M (Option (Nat × Glob)) := lookupGlobAs true key

/-- A definition without the types among its parameters. A definition made among the
variables of a result that binds a type (`Let $G$ be a group. For $g,h\in G$ we define
$[g,h]=ghg^{-1}h^{-1}$.`) is about that type and takes it with its classes where it is
stated in Lean (`{G : Type} [Group G]`); in the core it is a term about the type, and it is
used at every type with the same structures (`Tm.globAt`). What the result asks of the type
beyond the classes it was bound with (`regs`: `finite`, `compact`) is asked of the first
argument that is left (`pend`): the definition is meaningful where it holds. A notion of
the type itself (`A finite group $G$ is called … if …`) is a statement about the type, and
what is asked of the type is part of it. -/
def stripKinds (regs : Nat → List Ty) : Ty → List (Option Tm) → Tm → Tm → Ty × List (Option Tm) × Tm
  | .fn (.kind n) b, ds, .lam (.kind _) dom body, pend =>
    let asked := ((Tm.subst .tt 0 dom).dropUniv 64).conjuncts.filter fun c => match c with
      | .inst c => !(regs n).contains c
      | _ => true
    let ds' := (ds.drop 1).zipIdx.map fun (p, k) => p.map (Tm.subst .tt (k + 1))
    stripKinds regs b ds' (Tm.subst .tt 0 body) (asked.foldr Tm.mkAnd pend)
  | .fn a b, ds, .lam t dom body, pend =>
    let (b', ds', body') := stripKinds regs b (ds.drop 1) body .tt
    let d0 : List (Option Tm) :=
      if pend == .tt then ds.take 1 else
      [some (match ds.head?.join with
        | some p => Tm.lam a .tt (Tm.mkAnd pend (.app (Tm.shift 1 0 p) (.loc 0)))
        | none => Tm.lam a .tt pend)]
    (.fn a b', d0 ++ ds', .lam t (Tm.mkAnd pend dom) body')
  -- (a statement about the type: what is asked of the type is part of it)
  | ty, ds, v, pend => (ty, ds, if ty == .prop then Tm.mkAnd pend v else v)

/-- The parameters of a definition without the types among them (`stripKinds`), with their
domains written where the parameters that are left are bound. -/
def dropKinds (bs : List BindInfo) : List BindInfo :=
  bs.zipIdx.filterMap fun (b, j) => match b.ty with
    | .kind _ => none
    | _ =>
      let ks := (bs.take j).zipIdx.filterMap fun (c, i) => match c.ty with
        | .kind _ => some i
        | _ => none
      some { b with pred := ks.foldl (fun p i => p.map (Tm.subst .tt (j - i))) b.pred }

/-- The type of a term all of whose parts have the types that they need (`none`: it is not well formed). `gs`: the types of the definitions;
`ls`: those of the locals. A definition or a claim that is not well formed is no reading: it is refused here, and not first where it is stated in
Lean. -/
def wellFormed (V : Vocab) (gs : List Ty) : List Ty → Tm → Option Ty
  | _, .glob i => gs[i]?
  | ls, .loc i => ls[i]?
  | _, .prim p => some p.ty
  | _, .const i => V.const? i
  | ls, .app f x => match wellFormed V gs ls f, wellFormed V gs ls x with
    | some (.fn a b), some a' => if a == a' then some b else none
    | _, _ => none
  | ls, .lam t d b => match wellFormed V gs (t :: ls) d, wellFormed V gs (t :: ls) b with
    | some .prop, some c => some (.fn t c)
    | _, _ => none
  | _, .num _ => some .real
  | ls, .add x y | ls, .sub x y | ls, .mul x y | ls, .div x y => match wellFormed V gs ls x, wellFormed V gs ls y with
    | some .real, some .real => some .real
    | _, _ => none
  | ls, .neg x | ls, .abs x => match wellFormed V gs ls x with
    | some .real => some .real
    | _ => none
  | ls, .powNat x _ => wellFormed V gs ls x
  | ls, .cases c v r => match wellFormed V gs ls c, wellFormed V gs ls v, wellFormed V gs ls r with
    | some .prop, some a, some b => if a == b then some a else none
    | _, _, _ => none
  | _, .undef t | _, .numAt _ t => some t
  | ls, .eq x y | ls, .lt x y | ls, .le x y => match wellFormed V gs ls x, wellFormed V gs ls y with
    | some a, some b => if a == b then some .prop else none
    | _, _ => none
  | _, .tt | _, .inst _ => some .prop
  | ls, .not p => match wellFormed V gs ls p with
    | some .prop => some .prop
    | _ => none
  | ls, .and p q | ls, .or p q | ls, .imp p q | ls, .iff p q => match wellFormed V gs ls p, wellFormed V gs ls q with
    | some .prop, some .prop => some .prop
    | _, _ => none
  | ls, .all t b | ls, .ex t b => match wellFormed V gs (t :: ls) b with
    | some .prop => some .prop
    | _ => none
  | ls, .guard c e => match wellFormed V gs ls c with
    | some .prop => wellFormed V gs ls e
    | _ => none
  | ls, .the t b => match wellFormed V gs (t :: ls) b with
    | some .prop => some t
    | _ => none
  | _, .constAt i tys => (V.const? i).map (Ty.instPars tys)
  | _, .globAt i σ => (gs[i]?).map (Ty.substTvars σ)

/-- `t` with `(λ x, b) a` as `b` at `a`, wherever it stands, for λs without a domain (`n` bounds the
reductions one inside the other). -/
def betaDeep : Nat → Tm → Tm
  | 0, t => t
  | n + 1, .app f x => match betaDeep n f with
    | .lam _ .tt b => betaDeep n (Tm.subst x 0 b)
    | f' => .app f' (betaDeep n x)
  | n + 1, .lam t d b => .lam t (betaDeep n d) (betaDeep n b)
  | n + 1, .all t b => .all t (betaDeep n b)
  | n + 1, .ex t b => .ex t (betaDeep n b)
  | n + 1, .the t b => .the t (betaDeep n b)
  | n + 1, .and p q => .and (betaDeep n p) (betaDeep n q)
  | n + 1, .or p q => .or (betaDeep n p) (betaDeep n q)
  | n + 1, .imp p q => .imp (betaDeep n p) (betaDeep n q)
  | n + 1, .iff p q => .iff (betaDeep n p) (betaDeep n q)
  | n + 1, .not p => .not (betaDeep n p)
  | n + 1, .guard p e => .guard (betaDeep n p) (betaDeep n e)
  | n + 1, .eq x y => .eq (betaDeep n x) (betaDeep n y)
  | n + 1, .lt x y => .lt (betaDeep n x) (betaDeep n y)
  | n + 1, .le x y => .le (betaDeep n x) (betaDeep n y)
  | n + 1, .add x y => .add (betaDeep n x) (betaDeep n y)
  | n + 1, .sub x y => .sub (betaDeep n x) (betaDeep n y)
  | n + 1, .mul x y => .mul (betaDeep n x) (betaDeep n y)
  | n + 1, .div x y => .div (betaDeep n x) (betaDeep n y)
  | n + 1, .neg x => .neg (betaDeep n x)
  | n + 1, .abs x => .abs (betaDeep n x)
  | n + 1, .powNat x m => .powNat (betaDeep n x) m
  | n + 1, .cases p v r => .cases (betaDeep n p) (betaDeep n v) (betaDeep n r)
  | _ + 1, t => t

/-! ### Nouns before a formula

`the integer $x$ is positive` says that `x` is an integer and that it is positive. Where the text has said the first, the noun repeats it and adds nothing. While a claim
is put together, the part that a noun says is marked; when the claim is complete, `withoutSaid` takes out what the conditions before it say already. -/

/-- The mark behind a part of a statement that a noun before a formula says. -/
def nounSign : Tm := .and (.and .tt .tt) .tt

def nounPart (p : Tm) : Tm := .and p nounSign

/-- Whether a noun says a part of the term. -/
def hasNounPart : Tm → Bool
  | .and p q => q == nounSign || hasNounPart p || hasNounPart q
  | .app x y | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y | .or x y | .imp x y | .iff x y | .guard x y => hasNounPart x || hasNounPart y
  | .lam _ d b => hasNounPart d || hasNounPart b
  | .neg x | .abs x | .powNat x _ | .not x => hasNounPart x
  | .cases c v r => hasNounPart c || hasNounPart v || hasNounPart r
  | .all _ b | .ex _ b | .the _ b => hasNounPart b
  | _ => false

/-- The parts of a statement that nouns say, and the statement without them: `the integer $x$ is odd or $x=2$` is about an integer in both cases. -/
def nounFront : Tm → List Tm × Tm
  | .and p q =>
    if q == nounSign then ([.and p q], .tt) else
    let (a, p') := nounFront p
    let (b, q') := nounFront q
    (a ++ b, if a.isEmpty && b.isEmpty then .and p q else Tm.mkAnd p' q')
  | t => ([], t)

/-- Whether the facts `hs` say that a number is an integer: a numeral, a sum, a difference, a product or a power of integers. -/
def knownInteger (hs : List Tm) (t : Tm) : Bool :=
  hs.contains (.app (.prim .isInt) t) || hs.contains (.app (.prim .isNat) t) ||
  match t with
  | .num _ => true
  | .add x y | .sub x y | .mul x y => knownInteger hs x && knownInteger hs y
  | .neg x | .abs x | .powNat x _ => knownInteger hs x
  | _ => false

/-- Whether the facts `hs` say `c`: the same, or for a number a better bound. -/
def impliedBy (hs : List Tm) (c : Tm) : Bool :=
  let atLeast (t : Tm) (a : Nat) (strict : Bool) : Bool := (match t with | .num b => if strict then a < b else a ≤ b | _ => false) || hs.any fun h => match h with
    | .lt (.num b) t' => t' == t && a ≤ b
    | .le (.num b) t' => t' == t && (if strict then a < b else a ≤ b)
    | .app (.prim .isNat) t' => t' == t && a == 0 && !strict
    | _ => false
  hs.contains c || match c with
    | .tt => true
    | .app (.prim .isInt) t => knownInteger hs t
    | .app (.prim .isNat) t => knownInteger hs t && atLeast t 0 false
    | .lt (.num a) t => atLeast t a true
    | .le (.num a) t => atLeast t a false
    | _ => false

/-- What a condition says, one by one. -/
def factsOf (p : Tm) : List Tm := (betaDeep 16 p).conjuncts

/-! ### Powers of the elements of a group

In a group `a^n` is meant with an integer `n`, and in a monoid with a natural number. What `n` is may stand after the formula (`Then $a^{-n}=(a^n)^{-1}$ for all integers $n$.`), and a
finished statement knows it. -/

/-- Whether `t` is a natural number by the facts `hs`. -/
def knownNatural (hs : List Tm) (t : Tm) : Bool :=
  impliedBy hs (.app (.prim .isNat) t) || match t with
    | .num _ => true
    | .add x y | .mul x y => knownNatural hs x && knownNatural hs y
    | .powNat x _ => knownNatural hs x
    | _ => false

/-- The power `z^p` under the condition that `p` is a natural number, as its notation gives it: its constant, `z` and `p`. -/
def naturalPower : Tm → Option (Tm × Tm × Tm)
  | .guard (.app (.prim .isNat) p) e =>
    match (match e with | .guard _ e => e | e => e) with
    | .app (.app c z) q => if p == q then some (c, z, p) else none
    | _ => none
  | _ => none

/-- Whether a term has such a power. -/
def hasNaturalPower : Tm → Bool
  | .guard p e => (naturalPower (.guard p e)).isSome || hasNaturalPower p || hasNaturalPower e
  | .app x y | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y | .and x y | .or x y | .imp x y | .iff x y => hasNaturalPower x || hasNaturalPower y
  | .lam _ d b => hasNaturalPower d || hasNaturalPower b
  | .neg x | .abs x | .powNat x _ | .not x => hasNaturalPower x
  | .cases c v r => hasNaturalPower c || hasNaturalPower v || hasNaturalPower r
  | .all _ b | .ex _ b | .the _ b => hasNaturalPower b
  | _ => false

/-- The power with an integer in a type that has both, for the constant `c` of its power with a natural number: the constant, and where it is defined. -/
def integerPower (V : Vocab) (c : Tm) : Option (Tm × Option Tm) := do
  let constOf (m : Method) : Tm := match V.methodTys.find? fun e => e.1 == m.ty && e.2.1 == m.op with
    | some (_, _, tys) => .constAt m.const tys
    | none => .const m.const
  let m ← V.methods.find? fun m => m.op == .pow && constOf m == c
  let z ← V.methods.find? fun z => z.ty == m.ty && z.op == .fn w!"@zpow"
  some (constOf z, z.dom)

/-- A finished statement with the powers that are meant: with an integer, where the statement says that the exponent is one, and not that it is a natural number. `hs`: what is
known around `t`. -/
def settlePowers (V : Vocab) (hs : List Tm) (t : Tm) : Tm :=
  if !hasNaturalPower t then t else
  match t with
  | .guard p e =>
    let e' := settlePowers V (hs ++ factsOf p) e
    let power : Option Tm := do
      let (c, _, n) ← naturalPower (.guard p e)
      if !knownInteger hs n || knownNatural hs n then none else
      let (c', dom) ← integerPower V c
      let .app (.app _ z) _ := (match e' with | .guard _ x => x | x => x) | none
      let r : Tm := .app (.app c' z) n
      some (.guard (.app (.prim .isInt) n) (match dom with | some d => .guard (.app (.app d z) n) r | none => r))
    power.getD (.guard (settlePowers V hs p) e')
  | .and p q => .and (settlePowers V (hs ++ factsOf q) p) (settlePowers V (hs ++ factsOf p) q)
  | .imp p q => .imp (settlePowers V hs p) (settlePowers V (hs ++ factsOf p) q)
  | .all ty b => .all ty (settlePowers V (hs.map (Tm.shift 1 0)) b)
  | .ex ty b => .ex ty (settlePowers V (hs.map (Tm.shift 1 0)) b)
  | .the ty b => .the ty (settlePowers V (hs.map (Tm.shift 1 0)) b)
  | .lam ty d b =>
    let hs' := hs.map (Tm.shift 1 0)
    .lam ty (settlePowers V hs' d) (settlePowers V (hs' ++ factsOf d) b)
  | .cases c v r => .cases (settlePowers V hs c) (settlePowers V (hs ++ factsOf c) v) (settlePowers V hs r)
  | .or p q => .or (settlePowers V hs p) (settlePowers V hs q)
  | .iff p q => .iff (settlePowers V hs p) (settlePowers V hs q)
  | .app f x => .app (settlePowers V hs f) (settlePowers V hs x)
  | .add x y => .add (settlePowers V hs x) (settlePowers V hs y)
  | .sub x y => .sub (settlePowers V hs x) (settlePowers V hs y)
  | .mul x y => .mul (settlePowers V hs x) (settlePowers V hs y)
  | .div x y => .div (settlePowers V hs x) (settlePowers V hs y)
  | .eq x y => .eq (settlePowers V hs x) (settlePowers V hs y)
  | .lt x y => .lt (settlePowers V hs x) (settlePowers V hs y)
  | .le x y => .le (settlePowers V hs x) (settlePowers V hs y)
  | .neg x => .neg (settlePowers V hs x)
  | .abs x => .abs (settlePowers V hs x)
  | .powNat x n => .powNat (settlePowers V hs x) n
  | .not x => .not (settlePowers V hs x)
  | t => t

/-- The term without the parts of its nouns that `hs`, or the conditions before them, say already. A term without nouns stays as it is. -/
def withoutSaid (hs : List Tm) (t : Tm) : Tm :=
  if !hasNounPart t then t else
  match t with
  | .and p q =>
    if q == nounSign then (if (factsOf p).all (impliedBy hs) then .tt else p) else
    let p' := withoutSaid hs p
    let q' := withoutSaid (hs ++ factsOf p') q
    -- (`the integer $x$ divides $6$`: the verb says of `x` what the noun says)
    let twice : Bool := match p with
      | .and p0 s => s == nounSign && (factsOf p0).all (impliedBy (hs ++ factsOf q'))
      | _ => false
    if twice then q' else Tm.mkAnd p' q'
  | .imp p q =>
    let p' := withoutSaid hs p
    let q' := withoutSaid (hs ++ factsOf p') q
    if p' == .tt then q' else .imp p' q'
  | .guard p e =>
    let p' := withoutSaid hs p
    let e' := withoutSaid (hs ++ factsOf p') e
    if p' == .tt then e' else .guard p' e'
  | .all ty b => .all ty (withoutSaid (hs.map (Tm.shift 1 0)) b)
  | .ex ty b => .ex ty (withoutSaid (hs.map (Tm.shift 1 0)) b)
  | .the ty b => .the ty (withoutSaid (hs.map (Tm.shift 1 0)) b)
  | .lam ty d b =>
    let hs' := hs.map (Tm.shift 1 0)
    let d' := withoutSaid hs' d
    .lam ty d' (withoutSaid (hs' ++ factsOf d') b)
  | .cases c v r =>
    let c' := withoutSaid hs c
    .cases c' (withoutSaid (hs ++ factsOf c') v) (withoutSaid hs r)
  | .or p q => .or (withoutSaid hs p) (withoutSaid hs q)
  | .iff p q => .iff (withoutSaid hs p) (withoutSaid hs q)
  | .app f x => .app (withoutSaid hs f) (withoutSaid hs x)
  | .add x y => .add (withoutSaid hs x) (withoutSaid hs y)
  | .sub x y => .sub (withoutSaid hs x) (withoutSaid hs y)
  | .mul x y => .mul (withoutSaid hs x) (withoutSaid hs y)
  | .div x y => .div (withoutSaid hs x) (withoutSaid hs y)
  | .eq x y => .eq (withoutSaid hs x) (withoutSaid hs y)
  | .lt x y => .lt (withoutSaid hs x) (withoutSaid hs y)
  | .le x y => .le (withoutSaid hs x) (withoutSaid hs y)
  | .neg x => .neg (withoutSaid hs x)
  | .abs x => .abs (withoutSaid hs x)
  | .powNat x n => .powNat (withoutSaid hs x) n
  | .not x => .not (withoutSaid hs x)
  | t => t

/-- The domains of the arguments that follow, once the argument before them is `a`. The
domain of an argument is a predicate written where the argument itself (`loc 0`) and the
arguments before it (`loc 1` the latest, and so on) are bound, as inside the definition:
a domain may speak about the arguments before it (`Let $n\ge1$ and $x\in[0,n]$. Set
$r\coloneqq\frac1{x+1}$.` makes `r` a function of `n` and of `x\in[0,n]`). The `k`-th
following domain names `a` by `loc (k+1)`. -/
def domsAfter (a : Tm) (doms : List (Option Tm)) : List (Option Tm) :=
  doms.zipIdx.map fun (p, k) => p.map (Tm.subst a (k + 1))

/-! ### The domains of the words of the article

A word that the article defines for objects in a smaller domain (`A positive integer $n$ is called \emph{tame} if $n<10$.`) says two things of an object: that it is in the
domain, and the rest. Where a statement claims that `n` is tame, the domain is asked (`Tm.guard`), for the claim has a meaning only there. Where the word is a condition (`Let
$n$ be a tame integer.`, `If $n$ is tame, …`, `every tame integer`, `the set of all tame integers`), the domain is a condition too. The readings of the phrases say only the
rest; `withDomains` adds what is missing when a statement is complete, for then it is known what the conditions around the word say already. -/

/-- Where a part of a statement stands. -/
structure Spot where
  /-- In a condition: on the left of an implication. -/
  cond : Bool := false
  /-- For each bound variable, the innermost first, whether the words around the part speak of the objects for which it holds: there is one, or their set. -/
  own : List Bool := []
  /-- What is known there. -/
  before : List Tm := []
  /-- What the same condition says after the part. -/
  after : List Tm := []

/-- Under a further variable. -/
def Spot.under (s : Spot) (own : Bool) : Spot :=
  { s with own := own :: s.own, before := s.before.map (Tm.shift 1 0), after := s.after.map (Tm.shift 1 0) }

/-- In a term, or in a statement that is denied or compared: no condition. -/
def Spot.inside (s : Spot) : Spot := { s with cond := false, own := s.own.map fun _ => false, after := [] }

/-- Whether the facts `hs` say `c`: as `impliedBy`, and for a number also a better upper bound. -/
def saysAlready (hs : List Tm) (c : Tm) : Bool :=
  let atMost (t : Tm) (a : Nat) (strict : Bool) : Bool := (match t with | .num b => if strict then b < a else b ≤ a | _ => false) || hs.any fun h => match h with
    | .lt t' (.num b) => t' == t && b ≤ a
    | .le t' (.num b) => t' == t && (if strict then b < a else b ≤ a)
    | _ => false
  impliedBy hs c || match c with
    | .lt t (.num a) => atMost t a true
    | .le t (.num a) => atMost t a false
    | _ => false

/-- The definition of the article at the head of a term, with its types, the arguments and the conditions that are asked around it. -/
def appliedWord : Tm → List Tm → List Tm → Option (Nat × List (Nat × Ty) × List Tm × List Tm)
  | .guard c e, as, cs => appliedWord e as (cs ++ factsOf c)
  | .app f x, as, cs => appliedWord f (x :: as) cs
  | .glob i, as, cs => some (i, [], as, cs)
  | .globAt i σ, as, cs => some (i, σ, as, cs)
  | _, _, _ => none

/-- The term without the conditions `cs` that are asked around its head. -/
def unguarded (cs : List Tm) : Tm → Tm
  | .guard c e => if (factsOf c).all cs.contains then unguarded cs e else .guard c (unguarded cs e)
  | .app f x => .app (unguarded cs f) x
  | t => t

/-- What the domains `doms` say of the arguments, one by one, each with the argument that it is about. -/
def asksOf : List (Option Tm) → List Tm → List (Tm × Tm)
  | _, [] => []
  | [], _ => []
  | p :: ps, a :: as =>
    (match p with
      | some p => (factsOf (.app (Tm.subst a 0 p) a)).map fun c => (c, a)
      | none => []) ++ asksOf (domsAfter a ps) as

/-- The term with the variable `k` as one that is bound directly around it. -/
def boundLoc (k : Nat) (t : Tm) : Tm :=
  let mark := 1000000000
  Tm.abstractGlob mark 0 (Tm.shift 1 0 (Tm.subst (.glob mark) k (Tm.shift 1 (k + 1) t)))

/-- A word of the article that is said of its arguments, with the parts of its domain that nothing around it says: as a condition where it is one (`Spot.cond`,
`Spot.own`), and else asked. What a phrase does not ask, and what the same condition says after it, is not said again. -/
def saidWhere (W : List (Nat × Ty × List (Option Tm))) (tvs : List (List Nat)) (s : Spot) (t : Tm) : Tm :=
  match appliedWord t [] [] with
  | none => t
  | some (i, σ, as, asked) =>
    match W.lookup i with
    | none => t
    | some (_, doms) =>
      if doms.length != as.length then t else
      let doms := if σ.isEmpty then doms else doms.map (·.map (Tm.atTypes tvs σ))
      let all := asksOf doms as
      let new := all.filter fun (c, _) => !saysAlready s.before c && (saysAlready asked c || !saysAlready (s.before ++ s.after) c)
      let isCond (a : Tm) : Bool := s.cond || match a with | .loc k => s.own.getD k false | _ => false
      let conds := ((new.filter fun (_, a) => isCond a).map (·.1)).eraseDups
      let still := ((new.filter fun (_, a) => !isCond a).map (·.1)).eraseDups
      if conds.isEmpty && still.all (saysAlready asked) then t else
      let t := unguarded (all.map (·.1)) t
      let t := if still.isEmpty then t else .guard (still.foldr Tm.mkAnd .tt) t
      if conds.isEmpty then t else .and (conds.foldr Tm.mkAnd .tt) t

/-- The same for a word without its object, as the noun of `the set of all gems` is: it is said of a variable of its own. -/
def saidAlone (W : List (Nat × Ty × List (Option Tm))) (tvs : List (List Nat)) (s : Spot) (t : Tm) : Tm :=
  let rec argTy : Nat → Ty → Option Ty
    | 0, .fn a _ => some a
    | n + 1, .fn _ b => argTy n b
    | _, _ => none
  match appliedWord t [] [] with
  | none => t
  | some (i, σ, as, _) =>
    match W.lookup i with
    | none => t
    | some (ty, doms) =>
      if doms.length != as.length + 1 then saidWhere W tvs s t else
      match argTy as.length ty with
      | none => t
      | some a =>
        let b := Tm.app (Tm.shift 1 0 t) (.loc 0)
        let b' := saidWhere W tvs (s.under true) b
        if b' == b then t else .lam (a.substTvars σ) .tt b'

/-- What the conditions in front of a statement say, `If $A$, then if $B$, …`. -/
def conditionsAhead : Nat → Tm → List Tm
  | n + 1, .imp p q => factsOf p ++ conditionsAhead n q
  | _, _ => []

/-- The statement in which every word of the article (`W`, `St.wordDoms`) stands with its domain. `part`: the term is the head of a longer one, or a condition is asked
around it. A term without such words stays as it is. -/
def withDomains (W : List (Nat × Ty × List (Option Tm))) (tvs : List (List Nat)) : Nat → Spot → Bool → Tm → Tm
  | 0, _, _, t => t
  | n + 1, s, part, t =>
    let go := withDomains W tvs n
    let i := s.inside
    let whole (t : Tm) : Tm := if part then t else saidAlone W tvs s t
    let isPhrase : Tm → Bool
      | .app (.lam _ _ _) _ | .app (.app (.lam _ _ _) _) _ => true
      | _ => false
    match t with
    | .glob _ | .globAt _ _ => whole t
    | .app f x =>
      -- (a phrase that is said of an object: its words are about the object)
      match f with
      | .lam ty .tt b =>
        let r := Tm.subst x 0 b
        let r' := go s part r
        if r' == r then t else (match x with
          | .loc k => .app (.lam ty .tt (boundLoc k r')) x
          | _ => r')
      | .app (.lam _ .tt (.lam _ .tt b)) y =>
        let r := Tm.subst x 0 (Tm.subst y 1 b)
        let r' := go s part r
        if r' == r then t else r'
      | _ => whole (.app (go i true f) (go i false x))
    | .guard c e => whole (.guard (go i false c) (go { s with before := s.before ++ factsOf c } (!isPhrase e) e))
    | .and p q =>
      let p' := go { s with after := factsOf q ++ s.after } false p
      .and p' (go { s with before := s.before ++ factsOf p' } false q)
    | .or p q => .or (go s false p) (go s false q)
    | .imp p q =>
      let p' := go { s with cond := true, after := conditionsAhead 64 q } false p
      .imp p' (go { s with before := s.before ++ factsOf p' } false q)
    | .iff p q =>
      -- (`Let $T$ be the set of all tame integers.`: `n ∈ T` if and only if …, where the words are about the elements of `T`, as inside a set)
      let rec isSet : Tm → Bool
        | .loc (_ + 1) => true
        | .app f _ => isSet f
        | _ => false
      let isElement : Tm → Bool
        | .app f (.loc 0) => isSet f
        | _ => false
      let beside (x : Tm) : Spot := if s.cond && isElement x then { i with own := true :: i.own.drop 1 } else i
      .iff (go (beside q) false p) (go (beside p) false q)
    | .not p => .not (go i false p)
    | .all ty b => .all ty (go (s.under false) false b)
    | .ex ty b => .ex ty (go (s.under true) false b)
    | .the ty b => .the ty (go (s.under true) false b)
    | .lam ty d b =>
      let s := s.under true
      let d' := go { s with cond := true } false d
      .lam ty d' (go { s with before := s.before ++ factsOf d' } false b)
    | .cases c v r => .cases (go i false c) (go { i with before := s.before ++ factsOf c } false v) (go i false r)
    | .add x y => .add (go i false x) (go i false y)
    | .sub x y => .sub (go i false x) (go i false y)
    | .mul x y => .mul (go i false x) (go i false y)
    | .div x y => .div (go i false x) (go i false y)
    | .eq x y => .eq (go i false x) (go i false y)
    | .lt x y => .lt (go i false x) (go i false y)
    | .le x y => .le (go i false x) (go i false y)
    | .neg x => .neg (go i false x)
    | .abs x => .abs (go i false x)
    | .powNat x k => .powNat (go i false x) k
    | t => t

/-- Whether a definition is a word with a domain: a statement about its arguments without a symbol. -/
def hasWordDomain (g : Glob) : Bool :=
  let rec says : Nat → Ty → Bool
    | 0, .prop => true
    | n + 1, .fn _ b => says n b
    | _, _ => false
  g.key.isEmpty && says g.doms.length g.ty && g.doms.any fun p => p.any fun p => !(factsOf (.app p (.loc 0))).isEmpty

/-- A number in figures, as a fraction. -/
def figure : Tm → Option (Int × Nat)
  | .num n => some (n, 1)
  | .neg t => (figure t).map fun (a, b) => (-a, b)
  | .div s t => match figure s, figure t with
    | some (a, b), some (.ofNat (c + 1), d) => some (a * d, b * (c + 1))
    | _, _ => none
  | _ => none

/-- Whether a number is visibly irrational: `\pi`, `e^q`, the root of a numeral that is no square, and their products, quotients and sums with fractions. -/
def visiblyIrrational : Tm → Bool
  | .prim .pi => true
  | .app (.prim (.realFn .exp)) q => (figure q).any (·.1 != 0)
  | .app (.app (.prim .rpow) (.num n)) q => (figure q).any (fun (a, b) => a * 2 == b) && !((List.range (n + 1)).any fun k => k * k == n)
  | .neg t | .guard _ t => visiblyIrrational t
  | .mul s t | .div s t =>
    (visiblyIrrational s && (figure t).any (·.1 != 0)) || ((figure s).any (·.1 != 0) && visiblyIrrational t)
  | .add s t | .sub s t => (visiblyIrrational s && (figure t).isSome) || ((figure s).isSome && visiblyIrrational t)
  | _ => false

/-- Whether a number is visibly no integer: irrational, or a fraction that is none. -/
def visiblyNoInteger (t : Tm) : Bool :=
  visiblyIrrational t || (figure t).any fun (a, b) => a % b != 0

/-! ### Conditions that hold for every number

The natural domain of a formula is written with the conditions under which its parts have a value: `1+x^2\ne0` for `\frac1{1+x^2}`, `0<1+x^2` for `\log(1+x^2)`, that `f`
is integrable for `\int_0^xf(t)\,dt`. Where such a condition holds for every number, the formula has a value everywhere, and its function is one on the whole line. The
functions of this section recognise that for the usual formulas: they compute bounds in figures of a term from its parts and from what is known of its letters. They only
leave a condition out of a domain. That the value exists on the whole domain is still asked of the definition, and of every claim (`Tm.defined`), so that nothing is taken for
granted here. -/

/-- A bound in figures, `p/q` with `0<q`, and whether the number itself is excluded. -/
structure NumBound where
  p : Int
  q : Nat := 1
  strict : Bool := false
  deriving BEq

/-- The sign of the difference of two bounds. -/
def NumBound.minus (a b : NumBound) : Int := a.p * (b.q : Int) - b.p * (a.q : Int)

def NumBound.neg (a : NumBound) : NumBound := { a with p := -a.p }

def NumBound.plus (a b : NumBound) : NumBound := ⟨a.p * (b.q : Int) + b.p * (a.q : Int), a.q * b.q, a.strict || b.strict⟩

/-- The product of two bounds of numbers that are not negative. -/
def NumBound.times (a b : NumBound) : NumBound :=
  ⟨a.p * b.p, a.q * b.q, (a.strict && b.strict) || (a.strict && 0 < b.p) || (b.strict && 0 < a.p)⟩

/-- The better one of two bounds from below (`up`), or from above. -/
def NumBound.better (up : Bool) (a b : NumBound) : NumBound :=
  let d := a.minus b
  if d == 0 then (if a.strict then a else b) else if (0 < d) == up then a else b

/-- What is known of a number: a bound from below and one from above. -/
structure NumRange where
  lo : Option NumBound := none
  hi : Option NumBound := none

namespace NumRange

def only (p : Int) (q : Nat := 1) : NumRange := ⟨some ⟨p, q, false⟩, some ⟨p, q, false⟩⟩

def isPos (r : NumRange) : Bool := r.lo.any fun a => 0 < a.p || (a.p == 0 && a.strict)
def isNonneg (r : NumRange) : Bool := r.lo.any (0 ≤ ·.p)
def neg (r : NumRange) : NumRange := ⟨r.hi.map .neg, r.lo.map .neg⟩

/-- Both of two things that are known. -/
def meet (r s : NumRange) : NumRange :=
  let one (up : Bool) (a b : Option NumBound) : Option NumBound := match a, b with
    | some a, some b => some (a.better up b)
    | a, b => a.orElse fun _ => b
  ⟨one true r.lo s.lo, one false r.hi s.hi⟩

/-- One of two ranges, it is not known which. -/
def join (r s : NumRange) : NumRange :=
  let one (up : Bool) (a b : Option NumBound) : Option NumBound := match a, b with
    | some a, some b => some (let d := a.minus b; if d == 0 then (if a.strict then b else a) else if (0 < d) == up then b else a)
    | _, _ => none
  ⟨one true r.lo s.lo, one false r.hi s.hi⟩

def add (r s : NumRange) : NumRange :=
  let one (a b : Option NumBound) : Option NumBound := match a, b with | some a, some b => some (a.plus b) | _, _ => none
  ⟨one r.lo s.lo, one r.hi s.hi⟩

def mul (r s : NumRange) : NumRange :=
  let up (r s : NumRange) : NumRange :=
    let one (a b : Option NumBound) : Option NumBound := match a, b with | some a, some b => some (a.times b) | _, _ => none
    ⟨one r.lo s.lo, one r.hi s.hi⟩
  if r.isNonneg then
    if s.isNonneg then up r s else if s.neg.isNonneg then (up r s.neg).neg else match r.hi, s.lo, s.hi with
      -- (a number of any sign times one that is not negative)
      | some b, some c, some d => ⟨some ⟨b.p * c.p, b.q * c.q, false⟩, some ⟨b.p * d.p, b.q * d.q, false⟩⟩
      | _, _, _ => {}
  else if r.neg.isNonneg then
    if s.isNonneg then (up r.neg s).neg else if s.neg.isNonneg then up r.neg s.neg else match r.lo, s.lo, s.hi with
      | some a, some c, some d => ⟨some ⟨a.p * d.p, a.q * d.q, false⟩, some ⟨a.p * c.p, a.q * c.q, false⟩⟩
      | _, _, _ => {}
  else if s.isNonneg then match s.hi, r.lo, r.hi with
      | some b, some c, some d => ⟨some ⟨b.p * c.p, b.q * c.q, false⟩, some ⟨b.p * d.p, b.q * d.q, false⟩⟩
      | _, _, _ => {}
  else {}

/-- `1/x` for a number `x` that is not `0`, as the fraction asks. -/
def inv (r : NumRange) : NumRange :=
  let up (r : NumRange) : NumRange :=
    ⟨some (match r.hi with | some b => if 0 < b.p then ⟨b.q, b.p.toNat, b.strict⟩ else ⟨0, 1, true⟩ | none => ⟨0, 1, true⟩),
      r.lo.bind fun a => if 0 < a.p then some ⟨a.q, a.p.toNat, a.strict⟩ else none⟩
  if r.isNonneg then up r else if r.neg.isNonneg then (up r.neg).neg else {}

def abs (r : NumRange) : NumRange :=
  if r.isNonneg then r else if r.neg.isNonneg then r.neg else
  -- (of `-1<x\le1` the end `1` is one of the values)
  ⟨some ⟨0, 1, false⟩, (join ⟨none, r.lo.map .neg⟩ ⟨none, r.hi⟩).hi⟩

def pow (r : NumRange) (n : Nat) : NumRange :=
  let each (r : NumRange) : NumRange :=
    let one (a : NumBound) : NumBound := ⟨a.p ^ n, a.q ^ n, a.strict⟩
    ⟨r.lo.map one, r.hi.map one⟩
  if n == 0 then only 1 else
  let r := if n % 2 == 0 then r.abs else r
  if n ≤ 32 then each r else if r.isPos then ⟨some ⟨0, 1, true⟩, none⟩ else if r.isNonneg then ⟨some ⟨0, 1, false⟩, none⟩ else {}

/-- Whether the number is at least, or at most, `1`. -/
def atLeastOne (r : NumRange) : Bool := r.lo.any fun a => (a.q : Int) ≤ a.p
def atMostOne (r : NumRange) : Bool := r.hi.any fun a => a.p ≤ (a.q : Int)

/-- `x^p` with a real exponent, for a number `x` that is not negative. -/
def rpow (x p : NumRange) : NumRange :=
  ⟨some (if (x.atLeastOne && p.isNonneg) || (x.isPos && x.atMostOne && p.neg.isNonneg) then ⟨1, 1, false⟩ else ⟨0, 1, x.isPos⟩),
    if (x.atMostOne && p.isNonneg) || (x.atLeastOne && p.neg.isNonneg) then some ⟨1, 1, false⟩ else none⟩

/-- The same for an integer: the bounds are integers. -/
def ofInteger (r : NumRange) : NumRange :=
  ⟨r.lo.map fun a => ⟨if a.strict then a.p / (a.q : Int) + 1 else -(-a.p / (a.q : Int)), 1, false⟩,
    r.hi.map fun a => ⟨if a.strict then -(-a.p / (a.q : Int)) - 1 else a.p / (a.q : Int), 1, false⟩⟩

end NumRange

/-- The coefficients of `c+bx+ax^2` in the number `x`, as fractions `p/q` with `0<q`. `none`: the term is no such polynomial with coefficients in figures. -/
def quadraticIn (x : Tm) : Nat → Tm → Option ((Int × Nat) × (Int × Nat) × (Int × Nat))
  | 0, _ => none
  | f + 1, t =>
    let plus (a b : Int × Nat) : Int × Nat := (a.1 * (b.2 : Int) + b.1 * (a.2 : Int), a.2 * b.2)
    let times (a b : Int × Nat) : Int × Nat := (a.1 * b.1, a.2 * b.2)
    let zero : Int × Nat := (0, 1)
    let mul (u v : (Int × Nat) × (Int × Nat) × (Int × Nat)) : Option ((Int × Nat) × (Int × Nat) × (Int × Nat)) :=
      let (c, b, a) := u
      let (c', b', a') := v
      -- (of degree two at most)
      if (b.1 != 0 && a'.1 != 0) || (a.1 != 0 && b'.1 != 0) || (a.1 != 0 && a'.1 != 0) then none else
      some (times c c', plus (times c b') (times b c'), plus (plus (times c a') (times a c')) (times b b'))
    if t == x then some (zero, (1, 1), zero) else
    match figure t with
    | some (p, q) => if q == 0 then none else some ((p, q), zero, zero)
    | none => match t with
      | .add u v => do
        let (c, b, a) ← quadraticIn x f u
        let (c', b', a') ← quadraticIn x f v
        some (plus c c', plus b b', plus a a')
      | .sub u v => do
        let (c, b, a) ← quadraticIn x f u
        let (c', b', a') ← quadraticIn x f (.neg v)
        some (plus c c', plus b b', plus a a')
      | .neg u => (quadraticIn x f u).map fun (c, b, a) => ((-c.1, c.2), (-b.1, b.2), (-a.1, a.2))
      | .mul u v => do mul (← quadraticIn x f u) (← quadraticIn x f v)
      | .div u v => match figure v with
        | some (.ofNat (n + 1), d) => do
          let (c, b, a) ← quadraticIn x f u
          let by_ : Int × Nat := (d, n + 1)
          some (times c by_, times b by_, times a by_)
        | _ => none
      | .powNat u 2 => do
        let u ← quadraticIn x f u
        mul u u
      | _ => none

/-- The letters and the values of functions of which a term is a polynomial. -/
def polynomialLetters : Tm → List Tm
  | .add u v | .sub u v | .mul u v => polynomialLetters u ++ polynomialLetters v
  | .neg u | .powNat u _ | .div u _ => polynomialLetters u
  | .loc i => [.loc i]
  | .app f x => [.app f x]
  | _ => []

/-- The least value of `c+bx+ax^2` with `0<a`, or the greatest one with `a<0`: `x^2+x+1` is at least `\frac34`. -/
def quadraticRange (t : Tm) : NumRange :=
  match (polynomialLetters t).eraseDups with
  | [x] => match quadraticIn x 32 t with
    | some (c, b, a) =>
      -- (`c-\frac{b^2}{4a}`)
      let p : Int := 4 * a.1 * c.1 * ((b.2 * b.2 : Nat) : Int) - b.1 * b.1 * ((a.2 * c.2 : Nat) : Int)
      let q : Int := 4 * a.1 * ((c.2 * b.2 * b.2 : Nat) : Int)
      if 0 < a.1 then ⟨some ⟨p, q.toNat, false⟩, none⟩ else if a.1 < 0 then ⟨none, some ⟨-p, (-q).toNat, false⟩⟩ else {}
    | none => {}
  | _ => {}

/-- Whether an exponent is visibly even. -/
def visiblyEven (hs : List Tm) : Tm → Bool
  | .num n => n % 2 == 0
  | .mul x y => (visiblyEven hs x && knownInteger hs y) || (knownInteger hs x && visiblyEven hs y)
  | .add x y | .sub x y => visiblyEven hs x && visiblyEven hs y
  | .neg x => visiblyEven hs x
  | _ => false

/-- The conditions that follow from the condition `h` about the factors of a product and the base of a power: `x\ne0` from `x^2\ne0`, from `\sqrt x\ne0` and
from `0<x^2`. -/
def factsBehind : Nat → Tm → List Tm
  | 0, h => [h]
  | f + 1, h => h :: match h with
    | .not (.eq x (.num 0)) => match x with
      | .mul a b => factsBehind f (.not (.eq a (.num 0))) ++ factsBehind f (.not (.eq b (.num 0)))
      | .div a _ => factsBehind f (.not (.eq a (.num 0)))
      | .neg a | .abs a => factsBehind f (.not (.eq a (.num 0)))
      | .powNat a n => if n == 0 then [] else factsBehind f (.not (.eq a (.num 0)))
      | .guard _ (.app (.app (.prim .rpow) a) p) => if (figure p).any (0 < ·.1) then factsBehind f (.not (.eq a (.num 0))) else []
      | _ => []
    | .not (.eq (.num 0) x) => if x == .num 0 then [] else factsBehind f (.not (.eq x (.num 0)))
    -- (`0<x^2`, `0<|x|`)
    | .lt (.num 0) x => factsBehind f (.not (.eq x (.num 0)))
    | _ => []

/-- What a list of conditions says, one by one, with what follows from them for the parts of a term. -/
def sureFacts (hs : List Tm) : List Tm := (hs.flatMap factsOf).flatMap (factsBehind 8)

/-- The value of a function of the article at its arguments, by its definition (`vals`), and the conditions of its domain. -/
def unfolded (vals : List Tm) : Nat → Tm → Option (Tm × Tm)
  | 0, _ => none
  | f + 1, t => match t with
    | .glob i => (vals[i]?).map fun v => (.tt, v)
    | .guard c e => (unfolded vals f e).map fun (d, v) => (Tm.mkAnd c d, v)
    | .app g x => match unfolded vals f g with
      | some (c, .lam _ d b) => some (Tm.mkAnd c (Tm.subst x 0 d), Tm.subst x 0 b)
      | _ => none
    | _ => none

/-- The bounds in figures of the number `t` by the facts `hs` and the definitions `vals`. `d`: how often a fact about a letter may lead to another letter
(`s\le x` and `x\le1`), and a value of a function of the article to its formula. -/
def numRange (vals : List Tm) : Nat → Nat → List Tm → Tm → NumRange
  | 0, _, _, _ => {}
  | f + 1, d, hs, t =>
    let go := numRange vals f d hs
    let part : NumRange := match t with
      | .num n => .only n
      | .prim .pi => ⟨some ⟨314, 100, true⟩, some ⟨315, 100, true⟩⟩
      | .guard c e => numRange vals f d (hs ++ sureFacts [c]) e
      | .neg x => (go x).neg
      | .abs x => (go x).abs
      | .add x y => ((go x).add (go y)).meet (quadraticRange t)
      | .sub x y => if x == y then .only 0 else ((go x).add (go y).neg).meet (quadraticRange t)
      | .mul x y => if x == y then (go x).pow 2 else (go x).mul (go y)
      | .div x y => (go x).mul (go y).inv
      | .powNat x n => (go x).pow n
      | .app (.prim (.realFn .exp)) x =>
        let r := go x
        ⟨some (if r.isNonneg then ⟨1, 1, r.isPos⟩ else ⟨0, 1, true⟩), if r.neg.isNonneg then some ⟨1, 1, r.neg.isPos⟩ else none⟩
      | .app (.prim (.realFn .log)) x =>
        let r := go x
        ⟨if r.atLeastOne then some ⟨0, 1, false⟩ else none, if r.atMostOne then some ⟨0, 1, false⟩ else none⟩
      | .app (.prim (.realFn .sin)) _ | .app (.prim (.realFn .cos)) _ => ⟨some ⟨-1, 1, false⟩, some ⟨1, 1, false⟩⟩
      | .app (.app (.prim .rpow) x) p => (go x).rpow (go p)
      | .app (.app (.prim .zpow) x) p =>
        match figure p with
        | some (.ofNat n, 1) => (go x).pow n
        | _ =>
          let r := go x
          let r := if visiblyEven hs p then (if hs.contains (.not (.eq x (.num 0))) then r.abs.meet ⟨some ⟨0, 1, true⟩, none⟩ else r.abs) else r
          if r.isNonneg then r.rpow (go p) else {}
      | .app (.app (.prim .min) x) y =>
        let (r, s) := (go x, go y)
        ⟨(r.join s).lo, (r.meet s).hi⟩
      | .app (.app (.prim .max) x) y =>
        let (r, s) := (go x, go y)
        ⟨(r.meet s).lo, (r.join s).hi⟩
      | .app (.prim .floor) x => ⟨((go x).lo).map fun a => ⟨a.p / (a.q : Int), 1, false⟩, (go x).hi⟩
      | .app (.prim .ceil) x => ⟨(go x).lo, ((go x).hi).map fun a => ⟨-(-a.p / (a.q : Int)), 1, false⟩⟩
      | .app (.prim .factorial) _ => ⟨some ⟨1, 1, false⟩, none⟩
      | .app (.app (.prim .binom) _) _ => ⟨some ⟨0, 1, false⟩, none⟩
      | .app (.app (.app (.prim .finSum) _) _) (.lam _ c b) =>
        if (numRange vals f d (hs.map (Tm.shift 1 0) ++ sureFacts [c]) b).isNonneg then ⟨some ⟨0, 1, false⟩, none⟩ else {}
      | .cases c v r => (numRange vals f d (hs ++ sureFacts [c]) v).join (go r)
      | .app _ _ | .glob _ => match d with
        | 0 => {}
        | d + 1 => match unfolded vals 16 t with
          | some (_, e) => numRange vals f d hs e
          | none => {}
      | _ => {}
    -- (the bounds that the facts give the term itself)
    -- (`|x|<1` bounds `x` on both sides)
    let around (u : Option NumBound) : NumRange := ⟨u.map .neg, u⟩
    let said : NumRange := hs.foldl (fun r h => match h, d with
      | .le a b, d + 1 =>
        let r := if b == t then r.meet ⟨(numRange vals f d hs a).lo, none⟩ else r
        let r := if a == .abs t then r.meet (around (numRange vals f d hs b).hi) else r
        if a == t then r.meet ⟨none, (numRange vals f d hs b).hi⟩ else r
      | .lt a b, d + 1 =>
        let open_ (x : Option NumBound) : Option NumBound := x.map fun a => { a with strict := true }
        let r := if b == t then r.meet ⟨open_ (numRange vals f d hs a).lo, none⟩ else r
        let r := if a == .abs t then r.meet (around (open_ (numRange vals f d hs b).hi)) else r
        if a == t then r.meet ⟨none, open_ (numRange vals f d hs b).hi⟩ else r
      | .eq a b, d + 1 => if a == t then r.meet (numRange vals f d hs b) else if b == t then r.meet (numRange vals f d hs a) else r
      | .app (.prim .isNat) a, _ => if a == t then r.meet ⟨some ⟨0, 1, false⟩, none⟩ else r
      | _, _ => r) {}
    -- (`x\le y` for `y-x`)
    let between : NumRange := match t with
      | .sub x y => hs.foldl (fun r h => match h with
        | .le a b => if a == y && b == x then r.meet ⟨some ⟨0, 1, false⟩, none⟩ else if a == x && b == y then r.meet ⟨none, some ⟨0, 1, false⟩⟩ else r
        | .lt a b => if a == y && b == x then r.meet ⟨some ⟨0, 1, true⟩, none⟩ else if a == x && b == y then r.meet ⟨none, some ⟨0, 1, true⟩⟩ else r
        | _ => r) {}
      | _ => {}
    let r := (part.meet said).meet between
    let r := if knownInteger hs t then r.ofInteger else r
    -- (a number that is not `0`, and the absolute value and the square of one)
    let nonzero (x : Tm) : Bool := hs.contains (.not (.eq x (.num 0)))
    let away : Bool := nonzero t || match t with
      | .abs x => nonzero x
      | .powNat x n => n % 2 == 0 && nonzero x
      | .mul x y => x == y && nonzero x
      | .sub x y => hs.contains (.not (.eq x y)) || hs.contains (.not (.eq y x))
      | _ => false
    let push (a : NumBound) : NumBound := if away && a.p == 0 then { a with strict := true } else a
    ⟨r.lo.map push, r.hi.map push⟩

/-- Whether `a\le b` (`strict`: `a<b`) follows from the facts by going from one number to the next, `a\le s` and `s\le b`. -/
def sureBelow (hs : List Tm) : Nat → Bool → Tm → Tm → Bool
  | 0, _, _, _ => false
  | f + 1, strict, a, b => (a == b && !strict) || hs.any fun h => match h with
    | .le x y => x == a && sureBelow hs f strict y b
    | .lt x y => x == a && sureBelow hs f false y b
    | _ => false

/-- The denial of a comparison. -/
def deniedComparison : Tm → Option Tm
  | .lt a b => some (.le b a)
  | .le a b => some (.lt b a)
  | .eq a b => some (.not (.eq a b))
  | .not (.eq a b) => some (.eq a b)
  | _ => none

/-- The parts of a condition with `or`. -/
def orParts : Tm → List Tm
  | .or p q => orParts p ++ orParts q
  | p => [p]

/-- Whether comparisons are all cases that there are: two numbers are compared in them, and each order of the two is in one. -/
def allOrders (ps : List Tm) : Bool :=
  let orders (t : Tm) : Option (Tm × Tm × List Nat) := match t with
    | .lt a b => some (a, b, [0])
    | .le a b => some (a, b, [0, 1])
    | .eq a b => some (a, b, [1])
    | .not (.eq a b) => some (a, b, [0, 2])
    | _ => none
  ps.any fun p => match orders p with
    | some (a, b, _) => [0, 1, 2].all (ps.flatMap fun q => match orders q with
        | some (c, d, ks) => if a == c && b == d then ks else if a == d && b == c then ks.map (2 - ·) else []
        | none => []).contains
    | none => false

/-- The values of functions in a term, `f(x)`, with letters that it does not bind. -/
def functionValues : Tm → List (Tm × Tm)
  | .app g x => (match g with | .loc i => [(.loc i, x)] | _ => []) ++ functionValues g ++ functionValues x
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y | .guard x y | .imp x y | .and x y | .or x y => functionValues x ++ functionValues y
  | .neg x | .abs x | .powNat x _ | .not x => functionValues x
  | _ => []

/-- What the facts `hs` say of all values of a function (`0<f(t)` for every `t`, `f` is positive), at the values that the condition `c` has. -/
def saidOfValues (hs : List Tm) (c : Tm) : List Tm :=
  (functionValues c).eraseDups.flatMap fun (g, x) => hs.flatMap fun h => match h with
    | .all .real p =>
      if !((functionValues p).any fun (g', y) => g' == Tm.shift 1 0 g && y == .loc 0) then [] else
      match betaDeep 16 (Tm.subst x 0 p) with
      | .imp d q => if (factsOf d).all fun d => d == .tt || hs.contains d then factsOf q else []
      | q => factsOf q
    | .app (.app (.prim (.fnProp k)) g') s =>
      if g' != g || !((factsOf (.app s x)).all fun d => d == .tt || hs.contains d) then [] else match k with
      | .pos => [.lt (.num 0) (.app g x)]
      | .nonneg => [.le (.num 0) (.app g x)]
      | _ => []
    | _ => []

mutual

/-- Whether the condition `c` holds by the facts `hs`, as far as the bounds in figures show it. `vals`: the definitions of the article. -/
def surely (vals : List Tm) : Nat → List Tm → Tm → Bool
  | 0, _, _ => false
  | f + 1, hs, c =>
    let hs := hs ++ (saidOfValues hs c).filter (!hs.contains ·)
    impliedBy hs c || match c with
    | .tt => true
    | .and p q => surely vals f hs p && surely vals f (hs ++ sureFacts [p]) q
    | .or p q => surely vals f hs p || surely vals f hs q || allOrders (orParts c) ||
        (deniedComparison p).any (fun p => surely vals f (hs ++ sureFacts [p]) q) || (deniedComparison q).any fun q => surely vals f (hs ++ sureFacts [q]) p
    | .imp p q => (orParts p).all fun p => surely vals f (hs ++ sureFacts [p]) q
    | .all _ p => surely vals f (hs.map (Tm.shift 1 0)) p
    | .lt a b => (numRange vals 32 2 hs (.sub b a)).isPos || sureBelow hs 4 true a b
    | .le a b => (numRange vals 32 2 hs (.sub b a)).isNonneg || sureBelow hs 4 false a b
    | .eq a b => a == b
    | .not (.lt a b) => surely vals f hs (.le b a)
    | .not (.le a b) => surely vals f hs (.lt b a)
    | .not (.eq a b) =>
      let r := numRange vals 32 2 hs (.sub a b)
      hs.contains (.not (.eq b a)) || r.isPos || r.neg.isPos || (match a, b with
        | .sub x y, .num 0 => surely vals f hs (.not (.eq x y))
        | .guard c e, .num 0 => surely vals f (hs ++ sureFacts [c]) (.not (.eq e (.num 0)))
        | .mul x y, .num 0 | .div x y, .num 0 => surely vals f hs (.not (.eq x (.num 0))) && surely vals f hs (.not (.eq y (.num 0)))
        | .powNat x _, .num 0 | .neg x, .num 0 | .abs x, .num 0 | .app (.app (.prim .zpow) x) _, .num 0 =>
          surely vals f hs (.not (.eq x (.num 0)))
        | _, _ => false)
    | .app (.prim .isInt) t => knownInteger hs t
    | .app (.prim .isNat) t => knownInteger hs t && (numRange vals 32 2 hs t).isNonneg
    -- (what is integrable: a continuous function between the ends of the integral)
    | .app (.app (.app (.prim .intervalIntegrable) (.lam _ _ b)) l) u =>
      let hs := hs.map (Tm.shift 1 0)
      let (l, u) := (Tm.shift 1 0 l, Tm.shift 1 0 u)
      -- (or a monotone one, `f(t)` itself)
      let oneWay (hs : List Tm) : Bool := match b with
        | .app g (.loc 0) | .guard _ (.app g (.loc 0)) => hs.any fun h => (orParts h).all fun h => match h with
          | .app (.app (.prim p) g') s => g' == g && (match p with
              | .strictMonoOn | .fnProp .monotone | .fnProp .antitone | .fnProp .strictAnti => true
              | _ => false) && surely vals f hs (.app s (.loc 0))
          | _ => false
        | _ => false
      let ends (l u : Tm) : Bool :=
        let hs := hs ++ [.le l (.loc 0), .le (.loc 0) u]
        surelySmooth vals f hs b || oneWay hs
      (surely vals f hs (.le u l) || ends l u) && (surely vals f hs (.le l u) || ends u l)
    | .app (.prim .ae) (.lam _ .tt p) => surely vals f (hs.map (Tm.shift 1 0)) p
    -- (the domain of a definition at an argument)
    | .app (.lam _ .tt b) x => surely vals f hs (Tm.subst x 0 b)
    | _ => false

/-- Whether the number `t` is a continuous function of its letter `loc 0`, which lies where the facts `hs` say. -/
def surelySmooth (vals : List Tm) : Nat → List Tm → Tm → Bool
  | 0, _, _ => false
  | f + 1, hs, t =>
    let go := surelySmooth vals f hs
    let free (t : Tm) : Bool := Tm.subst (.num 0) 0 t == Tm.subst (.num 1) 0 t
    free t || match t with
    | .loc _ => true
    | .add x y | .sub x y | .mul x y | .app (.app (.prim .min) x) y | .app (.app (.prim .max) x) y => go x && go y
    | .neg x | .abs x | .powNat x _ => go x
    | .div x y => go x && go y && surely vals f hs (.not (.eq y (.num 0)))
    | .app (.prim (.realFn .log)) x => go x && surely vals f hs (.lt (.num 0) x)
    | .app (.prim (.realFn .tan)) x => go x && surely vals f hs (.not (.eq (.app (.prim (.realFn .cos)) x) (.num 0)))
    | .app (.prim (.realFn _)) x => go x
    | .app (.app (.prim .rpow) x) p =>
      go x && go p && (surely vals f hs (.lt (.num 0) x) || (free p && surely vals f hs (.lt (.num 0) p) && surely vals f hs (.le (.num 0) x)))
    | .app (.app (.prim .zpow) x) p => go x && free p && (surely vals f hs (.le (.num 0) p) || surely vals f hs (.not (.eq x (.num 0))))
    | .guard c e => surely vals f hs c && go e
    | .app g x =>
      -- (a function that the text says to be continuous, on a set with these arguments)
      (free g && go x && hs.any fun h => match h with
        | .app (.app (.prim p) g') s => g' == g && (match p with
            | .continuousOn | .fnProp .differentiable | .fnProp .contDiff | .fnProp .lipschitz => true
            | _ => false) && surely vals f hs (.app s x)
        | _ => false) ||
      -- (a function that the article defines)
      match unfolded vals 16 t with
      | some (c, e) => surely vals f hs c && go e
      | none => false
    | _ => false

end

/-! ### Integers in a condition -/

/-- The numbers of which a condition says that they are integers, also through the phrases that it applies (`env`, `args`: as in `dividesByNoInteger`); `none`
where the text does not give the number. -/
def integersOf : List (Option Tm) → List (Option Tm) → Tm → List (Option Tm)
  | env, _, .and p q => integersOf env [] p ++ integersOf env [] q
  | env, args, .app f x =>
    let v : Option Tm := match x with | .loc k => (env[k]?).getD none | x => some x
    match f with
    | .prim .isInt => [v]
    | _ => integersOf env (v :: args) f
  | env, args, .lam _ _ b => integersOf ((args.head?).getD none :: env) (args.drop 1) b
  | env, args, .guard _ x => integersOf env args x
  | _, _, _ => []

/-- Whether a term says of several numbers together that they are integers, one of which is visibly none: the condition of `a multiple of $2\pi$`, of
`$x\equiv y\pmod{2\pi}$` and of `$\frac12$ divides $x$`, which no number fulfils. The numbers are those that the text gives, the arguments of the phrases:
`env` has the values of the bound letters where the term gives them, `args` the arguments that the term is applied to. (A phrase whose own words ask whether
`$\frac y4$ is an integer`, of a leap year `y`, says nothing wrong at `y=2026`.) -/
def dividesByNoInteger : List (Option Tm) → List (Option Tm) → Tm → Bool
  | env, _, .and p q =>
    let ints := integersOf env [] p ++ integersOf env [] q
    (ints.length ≥ 2 && ints.any fun t => t.any visiblyNoInteger) || dividesByNoInteger env [] p || dividesByNoInteger env [] q
  | env, args, .app f x =>
    let v : Option Tm := match x with | .loc k => (env[k]?).getD none | x => some x
    dividesByNoInteger env (v :: args) f || dividesByNoInteger env [] x
  | env, args, .lam _ d b => dividesByNoInteger ((args.head?).getD none :: env) [] d || dividesByNoInteger ((args.head?).getD none :: env) (args.drop 1) b
  | env, args, .guard f x => dividesByNoInteger env [] f || dividesByNoInteger env args x
  | env, args, .cases c v r => dividesByNoInteger env [] c || dividesByNoInteger env args v || dividesByNoInteger env args r
  | env, _, .or f x | env, _, .imp f x | env, _, .iff f x | env, _, .add f x | env, _, .sub f x | env, _, .mul f x | env, _, .div f x | env, _, .eq f x
  | env, _, .lt f x | env, _, .le f x => dividesByNoInteger env [] f || dividesByNoInteger env [] x
  | env, _, .neg x | env, _, .abs x | env, _, .powNat x _ | env, _, .not x => dividesByNoInteger env [] x
  | env, _, .all _ x | env, _, .ex _ x | env, _, .the _ x => dividesByNoInteger (none :: env) [] x
  | _, _, _ => false

/-- Whether a term says of anything that it is an integer. -/
def saysInt : Tm → Bool
  | .prim .isInt => true
  | .app f x | .and f x | .or f x | .imp f x | .iff f x | .guard f x | .add f x | .sub f x | .mul f x | .div f x | .eq f x | .lt f x | .le f x =>
    saysInt f || saysInt x
  | .lam _ d b => saysInt d || saysInt b
  | .cases c v r => saysInt c || saysInt v || saysInt r
  | .neg x | .abs x | .powNat x _ | .not x | .all _ x | .ex _ x | .the _ x => saysInt x
  | _ => false

/-- The same for a term as it is made, with the phrases of the vocabulary still applied to their arguments. -/
def speaksOfNoInteger (t : Tm) : Bool := saysInt t && dividesByNoInteger [] [] t

def noIntegerText : Codes :=
  w!"multiples, divisors and congruences are about integers here, and a number with $\\pi$, $e$, a root or a fraction is none: " ++
    w!"write the equation ($x=2k\\pi$ for some integer $k$)"

/-- A statement or a value with the domains of the words that it says (`withDomains`). -/
def fullWords (st : St) (t : Tm) (s : Spot := {}) : Tm :=
  if st.wordDoms.isEmpty then t else withDomains st.wordDoms (Tm.defTvars st.values) 4096 s false t

def addGlob (g : Glob) (v : Tm) : M Nat := do
  let st ← get
  let (g, v) := ({ g with doms := g.doms.map (·.map fun p => withoutSaid [] (fullWords st p { cond := true })) }, withoutSaid [] (settlePowers st.vocab [] (fullWords st v)))
  let V := (← get).vocab
  -- (a quantity that the article does not define is a constant after those of the vocabulary)
  let named : Bool := match v with | .const j => V.consts.length ≤ j | _ => false
  if !named && wellFormed V ((← get).globs.map (·.ty)) [] v != some g.ty then fail E.type
  if speaksOfNoInteger v then fail E.stop noIntegerText
  -- (a type that the article binds is no parameter of a definition)
  let rec kindArg : Ty → Bool
    | .fn (.kind _) _ => true
    | .fn _ b => kindArg b
    | _ => false
  let (g, v) : Glob × Tm ← (do
    if !kindArg g.ty then return (g, v)
    let tyVars := (← get).tyVars
    let (ty, doms, v') := stripKinds (fun n => ((tyVars[n]?).map (·.2)).getD []) g.ty g.doms v .tt
    pure ({ g with ty, doms }, v'))
  -- A definition is a closed term, and the domain of its `i`-th argument speaks only about
  -- that argument and the `i` arguments before it. A variable from outside would have no
  -- value in the definition (its conditions would then hold for an empty reason), and
  -- would be another variable wherever the definition is used.
  if Tm.shift 1 0 v != v || g.doms.zipIdx.any (fun (p, i) => p.any fun p => Tm.shift 1 (i + 1) p != p) then
    fail E.finding (w!"the definition of " ++ g.key ++ w!" uses a variable that is not one of its arguments (the domain of an argument depends on it): state the variable with the definition (For $n\\ge1$ and $x\\in[0,n]$, set $…$)")
  let st ← get
  -- (a name with a numeral as superscript, `\Phi^2`, and its letter alone, `\Phi`, cannot
  -- both be symbols: `\Phi^2` would be a name here and a square there)
  let clash := match powerName g.key with
    | some base => st.globs.any (·.key == base)
    | none => st.globs.any fun o => powerName o.key == some g.key
  if clash && !g.key.isEmpty then
    fail E.finding (w!"a symbol with a numeral as superscript ($\\Phi^2$) is a name only while its letter alone names nothing: here both " ++
      g.key ++ w!" and the other are defined; rename one of them")
  -- (a constant and a family written with a subscript may share their letter: `M` and `M_r`)
  let visibleIdx := (List.range st.globs.length).find? fun j =>
    (st.globs[j]?).any (fun o => o.key == g.key && o.family == g.family) && visibleIn st j
  match (if g.key.isEmpty then none else visibleIdx) with
  | some i =>
    -- a family extended to a further parameter domain (`κ_w` for `w∈[1/2,1)`, then `κ_b`
    -- for `b∈(0,1/2)`): from here on, the symbol names one family on the union, which
    -- is the earlier family on its domain; its definedness asks that a parameter in
    -- both domains have one value. Earlier uses keep the earlier family.
    let old := st.globs[i]!
    match old.family, g.family, old.doms.head?, g.doms.head?, v, old.ty with
    | true, true, some (some p1), some (some p2), .lam _ _ b2, .fn t cod =>
      -- (the same indices with another formula: `Let $a_n=n$ for $n\ge0$. … Let $a_n=n+1$ for $n\ge0$.`)
      let other : Bool := match st.values[i]? with | some (.lam _ _ b1) => b1 != b2 | _ => false
      if old.ty != g.ty || (p1 == p2 && other) then fail E.redefined g.key else
      let dom := Tm.lam t .tt (.or (.app p1 (.loc 0)) (.app p2 (.loc 0)))
      let val := Tm.lam t (.app dom (.loc 0))
        (.cases (.app p1 (.loc 0)) (.app (.glob i) (.loc 0)) (.cases (.app p2 (.loc 0)) b2 (.undef cod)))
      let rest := match g.doms with | _ :: r => r | [] => []
      set { st with globs := st.globs ++ [{ old with doms := some dom :: rest }], values := st.values ++ [val] }
      pure st.globs.length
    | _, _, _, _, _, _ => fail E.redefined g.key
  | none =>
    -- (a definition about a type that the article binds: without what the whole type makes
    -- trivial, as a claim about one, `Tm.dropUniv`)
    let v := if v.typed then v.dropUniv 4096 else v
    -- (a definition is stated with the structures of its types, not with their properties)
    if let some p := (st.vocab.propsMissing [] v).head? then
      let cname := ((p.conApp.map (·.1)).bind fun j => (st.vocab.tycon? j).map (·.name)).getD w!"property"
      fail E.finding (w!"a word of this definition is said of a type with the property `" ++ cname ++
        w!"`: a definition is made for the structures of its types; state the notion in a result that names the property")
    set { st with globs := st.globs ++ [g], values := st.values ++ [v],
                  wordDoms := if hasWordDomain g then st.wordDoms ++ [(st.globs.length, g.ty, g.doms)] else st.wordDoms }
    pure st.globs.length

/-- The notation of the article for the symbol `h` between two terms that is read here: the
latest of the article, or of the result or proof that is read. -/
def _root_.Leanify.St.symMacroFor (st : St) (h : Codes) : Option SymMacro :=
  (st.symMacros.filter fun (c : SymMacro) => c.sym == h &&
    c.env.all fun e => e == st.curEnv || st.curProved == some e || st.sentEnv == some e).getLast?

/-- The constants with which the reading follows the ends of morphisms (`Vocab.constIncl`): the
guards of an indexed sort (the source and the target of a morphism, `guard` and `guard2`), the
identity (`identity`), and the composition (the method `\circ` of the sort of the guards). -/
structure EndsConsts where
  guard : Nat
  guard2 : Nat
  ident : Option Nat
  comps : List Nat

def endsConsts (V : Vocab) : Option EndsConsts := do
  let g ← V.role? w!"guard"
  let g2 ← V.role? w!"guard2"
  let s ← match (V.const? g).getD .prop with
    | .fn s _ => some s
    | _ => none
  let comps := (V.generic.methods.filter fun m => m.op == .fn w!"\\circ" && m.ty == s &&
    (V.const? m.const).getD .prop == .fn s (.fn s s)).map (·.const)
  pure { guard := g, guard2 := g2, ident := V.role? w!"identity", comps }

/-- The source and the target of a morphism that a hypothesis of the variable `loc 0` names
(`source(f)(X) ∧ target(f)(Y)`, as the translator binds it, `f : X ⟶ Y`): where both are there
and do not name the variable. -/
def guardEnds (R : EndsConsts) (hyp : Tm) : Option (Tm × Tm) :=
  -- (the predicate of the binder applied to the variable, `(fun f => source f X ∧ …) f`)
  let rec parts : Nat → Tm → List Tm
    | 0, t => [t]
    | f + 1, .and p q => parts f p ++ parts f q
    | f + 1, .app (.lam _ .tt b) x => parts f (Tm.subst x 0 b)
    | _, .tt => []
    | _, t => [t]
  let ps := parts 16 hyp
  let endOf (g : Nat) : Option Tm := ps.findSome? fun p => match p with
    | .app (.app (.constAt i _) (.loc 0)) a =>
      if i == g && Tm.shift 1 0 (Tm.subst (.num 0) 0 a) == a then some a else none
    | _ => none
  match endOf R.guard, endOf R.guard2 with
  | some a, some b => some (a, b)
  | _, _ => none

/-- The ends of a morphism, where the reading knows them: a variable bound with its source and
target, an identity, a composite. `env`: the ends of the variables, the nearest first. -/
def termEnds (R : EndsConsts) (env : List (Option (Tm × Tm))) : Tm → Option (Tm × Tm)
  | .loc i => (env[i]?).join
  | .guard _ e => termEnds R env e
  | .app (.constAt c _) x => if R.ident == some c then some (x, x) else none
  | .app (.app (.constAt c _) g) f =>
    if R.comps.contains c then
      match termEnds R env f, termEnds R env g with
      | some (a, _), some (_, d) => some (a, d)
      | _, _ => none
    else none
  | _ => none

/-- Two objects that are not the same object in Lean, whatever the variables are: two
different variables. Of other objects the reading does not decide (Lean may unfold them). -/
def objsDiffer : Tm → Tm → Bool
  | .loc i, .loc j => i != j
  | _, _ => false

/-- The ends of the variables under one more binder, whose own ends are `e`. -/
def pushEnds (e : Option (Tm × Tm)) (env : List (Option (Tm × Tm))) : List (Option (Tm × Tm)) :=
  e :: env.map (Option.map fun (a, b) => (Tm.shift 1 0 a, Tm.shift 1 0 b))

/-- An equation of two morphisms whose ends differ (`f = g` with `f : X ⟶ Y` and `g : X ⟶ Z`),
or a composite `g ∘ f` where `f` does not end where `g` begins: no statement of Lean, where a
morphism has its ends in its type. The finding, or `none`. Structural on the term. -/
def endsClash (R : EndsConsts) (env : List (Option (Tm × Tm))) : Tm → Option Codes
  | .all _ b =>
    let e := match b with
      | .imp p _ => guardEnds R p
      | _ => none
    endsClash R (pushEnds e env) b
  | .ex _ b => endsClash R (pushEnds (guardEnds R b) env) b
  | .lam _ d b => endsClash R (pushEnds none env) d <|> endsClash R (pushEnds none env) b
  | .the _ b => endsClash R (pushEnds none env) b
  | .eq x y =>
    let here : Option Codes := match termEnds R env x, termEnds R env y with
      | some (a, b), some (c, d) =>
        if objsDiffer a c || objsDiffer b d then
          some w!"the two sides of this equation are morphisms between different objects, so they cannot be equal: say what is meant of each (as an equation of morphisms with the same source and the same target)"
        else none
      | _, _ => none
    here <|> endsClash R env x <|> endsClash R env y
  | .app f x =>
    let here : Option Codes := match f with
      | .app (.constAt c _) g =>
        if R.comps.contains c then
          match termEnds R env x, termEnds R env g with
          | some (_, b), some (b', _) =>
            if objsDiffer b b' then
              some w!"this composite is not defined: the first morphism does not end where the second begins"
            else none
          | _, _ => none
        else none
      | _ => none
    here <|> endsClash R env f <|> endsClash R env x
  | .add x y | .sub x y | .mul x y | .div x y | .lt x y | .le x y | .and x y | .or x y | .imp x y
  | .iff x y | .guard x y => endsClash R env x <|> endsClash R env y
  | .neg x | .abs x | .powNat x _ | .not x => endsClash R env x
  | .cases c v r => endsClash R env c <|> endsClash R env v <|> endsClash R env r
  | _ => none

/-- Are the objects of the category `t` of the vocabulary in `Type 1`: the groups (`.tcon k`), the
modules over `R` (`.tapp (.tcon k) R`)? Not those of a category made from a category (the cochain
complexes in `C`): the constant of the role `built class` that makes it one asks that of `C`. -/
def largeCategory (V : Vocab) (cat : Nat) (t : Ty) : Bool :=
  match t with
  | .tcon _ => true
  | .tapp (.tcon k) _ => V.roles.any fun (r, i) => r == w!"built class" &&
      (match (V.const? i).getD .prop with
       | .tapp (.tcon c) (.tapp (.tcon k') (.par 0)) => c == cat && k == k'
       | _ => false) && !(V.needs i).contains (.tapp (.tcon cat) (.par 0))
  | _ => false

/-- Does the term need a functor category whose functors start at a large category that the article
names? The natural transformations of such functors are in `Type 1` too, and the categories of the
vocabulary have their morphisms in `Type`. -/
def transformsLarge (V : Vocab) (t : Tm) : Bool :=
  match (V.role? w!"functor op").bind fun i => match (V.const? i).getD .prop with
    | .fn (.tapp (.tapp (.tcon k) _) _) _ => some k
    | _ => none with
  | none => false
  | some k => (V.needsOf t).any fun c => match c with
    | .tapp (.tcon cat) (.tapp (.tapp (.tcon k') a) _) => k == k' && largeCategory V cat a
    | _ => false

/-- Whether a term binds a variable of a structure type (`Ty.tapp`), as a morphism of a
category is: only then does `addClaim` look for the constants of `endsConsts`. -/
def bindsTapp : Tm → Bool
  | .all t b | .ex t b | .the t b => (match t with | .tapp _ _ => true | _ => false) || bindsTapp b
  | .lam t d b => (match t with | .tapp _ _ => true | _ => false) || bindsTapp d || bindsTapp b
  | .app f x | .add f x | .sub f x | .mul f x | .div f x | .eq f x | .lt f x | .le f x | .and f x
  | .or f x | .imp f x | .iff f x | .guard f x => bindsTapp f || bindsTapp x
  | .neg x | .abs x | .powNat x _ | .not x => bindsTapp x
  | .cases c v r => bindsTapp c || bindsTapp v || bindsTapp r
  | _ => false

def addClaim (c : Claim) : M Nat := do
  let st ← get
  let c := { c with body := settlePowers st.vocab [] (fullWords st c.body) }
  if wellFormed st.vocab (st.globs.map (·.ty)) [] c.body != some .prop then fail E.type
  if speaksOfNoInteger c.body then fail E.stop noIntegerText
  -- (an equation or a composite of morphisms whose ends do not fit: refused, not given to Lean,
  -- where a morphism has its ends in its type, `endsClash`)
  if bindsTapp c.body then
    if let some R := endsConsts st.vocab then
      if let some msg := endsClash R [] c.body then fail E.finding msg
  -- (a claim about a type that the article binds: said of every such type, also where no
  -- formula of the sentence names the type (`Then $gh=hg$.` after `Let $G$ be an abelian
  -- group and $g,h\in G$`), with the classes of the binder in force or else those the
  -- type was first bound with; and without the conditions that the whole type makes
  -- trivial, `Tm.dropUniv`)
  -- (the types of the claim: those it names, and those of the definitions it uses)
  let tvs := Tm.defTvars st.values
  let closeTypes (body : Tm) : Tm :=
    (body.freeTvarsVia tvs).foldr (fun n acc =>
      let binder := (st.envBinders ++ st.fixed.map (·.2)).find? fun b => b.ty == .kind n
      let asked : Tm := match binder with
        | some b => (b.pred.map fun p => Tm.app p (.loc 0)).getD .tt
        | none => (((st.tyVars[n]?).map (·.2)).getD []).foldr (fun c a => Tm.mkAnd (.inst c) a) .tt
      Tm.all (.kind n) (Tm.mkImp asked (Tm.shift 1 0 acc))) body
  let typed := c.body.typedVia (Tm.defTyped st.values)
  -- (the types bound around the claim come before its own variables)
  let closedBody := (withoutSaid [] (closeTypes c.body)).dropUniv 4096
  let closedVars : List Codes := if c.vars.isEmpty then [] else (c.body.freeTvarsVia tvs).map (fun _ => []) ++ c.vars
  let closed := if typed then c.body.freeTvarsVia tvs else []
  -- (a constant that needs a property of a type, `IsDomain R`: a binder in force or a
  -- hypothesis of the claim states it)
  let V := st.vocab
  -- (or, of a category that the article names, the vocabulary)
  let known : List Ty := (V.tyClasses.filter fun e => match e.1 with | .tcon _ | .tapp _ _ => true | _ => false).flatMap (·.2)
  if let some p := (V.propsMissing (closedBody.insts ++ known) closedBody).head? then
    let cname := ((p.conApp.map (·.1)).bind fun j => (V.tycon? j).map (·.name)).getD w!"property"
    let tname : Codes := match p.conApp.bind (·.2.getLast?) with
      | some (.tvar n) => (((st.tyVars[n]?).map (·.1)).map (w!"$" ++ · ++ w!"$")).getD w!"the type"
      | _ => w!"the type"
    fail E.finding (w!"a word of this sentence is said of a type with the property `" ++ cname ++ w!"`, which the sentence does not state of " ++
      tname ++ w!": state it where the type is bound (Let … be a …) or as a hypothesis (If … is …)")
  unless known.isEmpty do
    if transformsLarge V closedBody then
      fail E.finding (w!"the natural transformations between functors that start at a category of the vocabulary (the category of groups) " ++
        w!"are too many for a type of the vocabulary: let the functors start at a category of the article (Let $C$ be a category)")
  let c := if typed then { c with body := closedBody, vars := closedVars } else { c with body := withoutSaid [] c.body }
  set { st with claims := st.claims ++ [c], closedKinds := st.closedKinds ++ closed }
  pure st.claims.length

/-- Whether a type is one of the elements of a structure (`\mathrm{El}` of the vocabulary, the elements of a type
that the article binds), or of sets, maps or relations of such elements. -/
def ofElements (V : Vocab) : Ty → Bool
  | .base k => V.types[k]? == some w!"\\mathrm{El}"
  | .tvar _ => true
  | .fn a b => ofElements V a || ofElements V b
  | _ => false

def lookupLocal : Scope → Codes → Option (Nat × Ty)
  | [], _ => none
  | (n, t) :: sc, x => if n == x then some (0, t) else (lookupLocal sc x).map fun (i, t) => (i + 1, t)

/-- The innermost local of the name whose type is as `p` says. -/
def lookupLocalTy (p : Ty → Bool) : Scope → Codes → Option (Nat × Ty)
  | [], _ => none
  | (n, t) :: sc, x => if n == x && p t then some (0, t) else (lookupLocalTy p sc x).map fun (i, t) => (i + 1, t)

/-- Whether the letter `k` of the scope has terms `$k_i$`: a sequence, a list `$x_1,\dots,x_n$`, or a family that the result introduces (`For every integer $n$ let
$a_n$ be …`). A function has none: beside a function `$f$`, `$f_t(x)\coloneqq f(tx)$` is another function, and `$f_2(x)$` is not `$f(2)\cdot x$`. -/
def hasTerms (st : St) (k : Codes) : Bool :=
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  st.seqs.any (·.1 == k) || st.infSeqs.any (fun (e, n) => n == k && here e) || st.families.any fun (e, n, _, _) => n == k && here e

/-- Is `h` a number, so that `h(a)` is a product: a bound real variable (`c`, `B_I` of a
convention), a sequence of real numbers at an index (`x_n`), or a defined real constant
(`d_0`)? -/
def numberHead (sc : Scope) (h : MT) : M Bool := do
  let ivs := (← get).vocab.intervals
  let num (t : Ty) : Bool := t == .real || ivs.any (·.ty == t)
  match h with
  | .id n =>
    match lookupLocal sc n with
    | some (_, t) => pure (num t)
    | none => pure ((← lookupGlob n).any fun (_, g) => g.ty == .real)
  | .sub (.id k) _ =>
    match (symKey h).bind (lookupLocal sc ·) with
    | some (_, t) => pure (num t)
    | none =>
      match lookupLocal sc k with
      | some (_, t) => pure (t == .fn .real .real && hasTerms (← get) k)
      | none => match symKey h with
        | some key => pure ((← lookupGlob key).any fun (_, g) => g.ty == .real)
        | none => pure false
  | _ => pure false

/-- Is `h` a product of numbers written by juxtaposition, so that `h(a)` is a product: a
number (`numberHead`), a numeral, or such a product before a bracket (`2k(2k+1)`)? Then
`k(2k+1)(a+b)^3` is `k(2k+1)\cdot(a+b)^3`: the exponent is of the last factor. -/
def productHead (sc : Scope) : Nat → MT → M Bool
  | 0, _ => pure false
  | fuel + 1, h => do
    if ← numberHead sc h then pure true else
    match h with
    | .num _ => pure true
    | .app g [_] => do
      if ← productHead sc fuel g then pure true else
      -- (`f(a)(a+1)^2`: the value of a real function is a number)
      match g with
      | .id n =>
        match lookupLocal sc n with
        | some (_, .fn _ t) => pure (t == .real)
        | some _ => pure false
        | none => pure ((← lookupGlob n).any fun (_, gl) => match gl.ty with | .fn _ t => t == .real | _ => false)
      | _ => pure false
    | .mul x y => do pure ((← productHead sc fuel x) && (← productHead sc fuel y))
    | _ => pure false

/-- Shift free local indices `≥ c` by `k`. -/
abbrev shift := Tm.shift

/-- Whether the name `key` of a symbol shows the letter `n`, as `\delta_n` and `C_{r,n}` do. -/
def keyShows (key n : Codes) : Bool :=
  let behind := key.dropWhile fun c => c != 95 && c != 94
  let isLetter (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || c == 92
  let rec words : List Nat → Codes → List Codes
    | [], w => [w]
    | c :: cs, w => if isLetter c then words cs (w ++ [c]) else w :: words cs []
  (words behind []).contains n

/-- The name of a definition of the article in a message: a word (`small`), or a symbol (`$N$`). -/
def saidName (st : St) (i : Nat) : Codes :=
  match ((st.notions ++ st.nouns ++ st.preds ++ st.prefixed).find? (·.2 == i)).map (·.1) with
  | some ws => [96] ++ (ws.intersperse [32]).flatten ++ [96]
  | none => match st.verbs.find? (·.2.2 == i) with
    | some (ws, _) => [96] ++ (ws.intersperse [32]).flatten ++ [96]
    | none => [36] ++ ((st.globs[i]?).map (·.key)).getD [] ++ [36]

/-- The finding about the symbol or the word `name`, which was defined with a letter `n` that the sentence binds anew. -/
def hiddenSaid (name n : Codes) : Codes :=
  w!"the sentence binds $" ++ n ++ w!"$ again, and " ++ name ++ w!" was defined with the earlier $" ++ n ++ w!"$: use another letter for the new one"

/-- Whether a finding is `hiddenSaid`. -/
def isHiddenSaid (said : Codes) : Bool := w!"the sentence binds $".isPrefixOf said

/-- The definition `i` takes its letter `n` from the place `j` of the scope: `N` of `Put $N=2n$.`, and `small` of `We call a real number $x$ \emph{small} if $x<c$.`
It was made with the letter in force there, and is not about another one that the sentence binds (`For all positive integers $m$ and $n$ we have $mn<N$.`, `For
all real numbers $a$ and $c$, if $a$ is small, then $a<c$.`), or that an earlier claim of the result has bound. The name of a symbol may show the letter
(`\delta_n`), and a letter that the sentence only introduces is the one of the definition (`For every integer $n\ge5$ we have $N\ge10$.`). -/
def notHidden (sc : Scope) (i : Nat) (n : Codes) (j : Nat) : M Unit := do
  let st ← get
  if st.defsBefore ≤ i || st.takenAt.any (fun (e, v) => v == n && st.holdsIn (some e)) || ((st.globs[i]?).any fun g => keyShows g.key n) then return
  let ofResult : Bool := (st.locals.lookup i).isSome
  let ofText : Bool := st.textLetters.contains n || st.again.aside.contains n
  let anew : Bool := st.again.outer + j < sc.length
  if anew && st.again.letters.contains n && (if ofResult then st.standing.contains n else ofText) then
    fail E.final (hiddenSaid (saidName st i) n)
  if ofResult || !ofText then return
  if anew && st.again.idle.contains n then modify fun st => { st with takenAt := (st.curEnv, n) :: st.takenAt }
  else if !st.again.letters.contains n && !st.again.idle.contains n && !st.ofText.contains n && st.openBinders.any (·.name == n) then
    fail E.final (w!"an earlier sentence binds $" ++ n ++ w!"$ again, and " ++ saidName st i ++ w!" was defined with the $" ++ n ++ w!"$ of the text: use another letter for the new one")

/-- The implicit parameters of definition `i`, as locals of the scope. -/
def implicitArgs (sc : Scope) (i : Nat) : M (List (Tm × Ty)) := do
  match (← get).implicits.lookup i with
  | some ns => ns.mapM fun n => do
    match lookupLocal sc n with
    | some (j, t) => do
      notHidden sc i n j
      pure (.loc j, t)
    | none => fail E.free n
  | none => pure []

/-- The key of the constant that the symbol `m` with the subscript `i` may name (`d_0`,
`z_-`): the whole symbol. A subscript that is a variable of the scope is an index
(`x_k` under `for every $k$` is the family `x` at `k`), unless the constant was defined
among the variables of a result with that variable as an implicit parameter: after
`Let $n\ge2$ and $\delta_n\coloneqq\frac1n$.`, the name of the symbol is `\delta_n`, and
each use of it takes the `n` of its context. -/
def subConstKey (sc : Scope) (m i : MT) : M (Option Codes) := do
  match i with
  | .id x =>
    if (lookupLocal sc x).isNone then pure (symKey m) else
    match symKey m with
    | some k =>
      match ← lookupGlob k with
      | some (h, _) => pure (if (((← get).implicits.lookup h).getD []).contains x then some k else none)
      | none => pure none
    | none => pure none
  | _ => pure (symKey m)

/-- Closed terms (predicates of globals) used under `n` binders need no shift,
but a predicate applied to a local must be written as an application. -/
def applyPred (p : Tm) (x : Tm) : Tm := .app p x

/-! ## Notation on the vocabulary's types

As in Python, where `+` calls the `__add__` of its operands' class, notation means
what the type of its operands says: real numbers are the core's, and a vocabulary
gives notation a meaning on its own types by `methods` (`Vocab.lean`). -/

/-- Whether a type is one of the vocabulary's own, or one that the article binds. -/
def isBase : Ty → Bool
  | .base _ | .tvar _ => true
  | _ => false

/-- Whether a term names the constant `i`. -/
def namesConst (i : Nat) : Nat → Tm → Bool
  | 0, _ => false
  | f + 1, t => match t with
    | .constAt j _ => i == j
    | .app g x => namesConst i f g || namesConst i f x
    | .lam _ d b => namesConst i f d || namesConst i f b
    | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
    | .and x y | .or x y | .imp x y | .iff x y | .guard x y => namesConst i f x || namesConst i f y
    | .neg x | .abs x | .powNat x _ | .not x => namesConst i f x
    | .all _ b | .ex _ b | .the _ b => namesConst i f b
    | _ => false

/-- The structures that a set of objects of the type `tx`, as a domain, has from that type:
each as its class at the new type (`par 0`), with the constant that says of the inclusion
that the structure is the one from `tx` (`Vocab.constIncl`, the roles `induced` and `induced
carrier`: the constant is said of a map between two types of one class, `Embedding` of two
topological spaces, `Isometry`, `GroupHom`). `induced`: of every subset (its topology, its
distances). `induced carrier`: of a subset that its binder says to be one that carries the
structure (`setPred` names a constant of the role `carrier` for that class: a subgroup is a
group, a subring a ring). A class that another of them gives is not a second structure. -/
def inducedOnDomain (tx : Ty) (setPred : Option Tm) : M (List (Ty × Nat)) := do
  let st ← get
  let V := st.vocab
  let have_ := V.classesAt (st.tyVars.map (·.2)) tx
  let cands : List (Ty × Nat) := (V.roles.filterMap fun ((r, i) : Codes × Nat) =>
    if r != w!"induced" && r != w!"induced carrier" then none else
    match V.needs i with
    | [c0, c1] =>
      -- (a class of one type, on both sides: the same structure)
      match c0.conApp, c1.conApp with
      | some (c, [.par 0]), some (c', [.par 1]) =>
        if c != c' || !V.givesClass have_ (c1.instPars [.par 0, tx]) then none else
        if r == w!"induced" then some (c0, i) else
        -- (the set carries the structure: its binder says so)
        let carrier := V.roles.any fun ((r', j) : Codes × Nat) => r' == w!"carrier" &&
          (V.needs j).any (fun n => (n.conApp.map (·.1)) == some c) &&
          (setPred.any fun p => namesConst j 64 p)
        if carrier then some (c0, i) else none
      | _, _ => none
    | _ => none)
  pure (cands.filter fun (c, _) => !cands.any fun (d, _) => d != c && V.givesClass [d] c)

/-- The type that the article binds as the letter `name` with the classes `cls`: the one
bound so before, or a new one, at which the entries of the vocabulary written for every
type are read from here on. -/
def bindType (name : Codes) (cls : List Ty) (props : List Ty := []) : M Nat := do
  -- (`cls` are the classes that carry the notation of the type; its properties, `finite`,
  -- `compact`, are hypotheses of the binder and do not make another type)
  -- (a set as a domain, `Notation.domainName`: with the structures that it has from the type
  -- of its objects, `inducedOnDomain`)
  let cls ← match name with
    | 92 :: 64 :: 83 :: setName => do
      let st ← get
      let V := st.vocab
      let incl : Option Nat := (V.role? w!"inclusion").bind fun i =>
        ((V.needs i).head?.bind (·.conApp)).map (·.1)
      let tx? : Option Ty := cls.findSome? fun c => match c.conApp with
        | some (c', [s, _]) => if some c' == incl then some s else none
        | _ => none
      match tx? with
      | some tx =>
        let setPred := ((st.envBinders ++ st.fixed.map (·.2)).find? fun b => b.name == setName).bind (·.pred)
        pure (cls ++ ((← inducedOnDomain tx setPred).map (·.1)).filter (!cls.contains ·))
      | none => pure cls
    | _ => pure cls
  let st ← get
  -- (the classes of a new type are stated with its number: `par 0` is the type)
  let at_ (n : Nat) : List Ty := cls.map (Ty.instPars [.tvar n])
  let n ← match (st.tyVars.zipIdx.find? fun ((k, cs), n) => k == name && cs == at_ n) with
    | some (_, n) => pure n
    | none =>
      let n := st.tyVars.length
      let V := st.vocab
      let classes := (st.tyVars.map (·.2)) ++ [at_ n]
      let V := V.withAdded ([V.addedFor V.generic [.tvar n] (at_ n)] ++
        -- (and the entries about types built from two types, `Matrix I I R`, at the pairs of
        -- this type with each type bound before it)
        V.pairsAt classes n ++
        -- (and the entries about a matrix and a map, with this type as the third for the maps
        -- read before it)
        st.tyMaps.flatMap fun e => V.pairMapsAt classes e.2.1 e.2.2 [n])
      set { st with tyVars := st.tyVars ++ [(name, at_ n)], vocab := V }
      pure n
  -- (the properties are those of this binder: another binder of the letter states its own)
  modify fun st => { st with tyProps := (n, props.map (Ty.instPars [.tvar n])) :: st.tyProps.filter (·.1 != n) }
  pure n

/-- A map of the type `t` is read: if it is one from a type that the article binds into
another such type or into a type with classes of its own (`ℝ`), the entries of the
vocabulary about maps are read between these two types from here on (once for each pair). -/
def ensureMaps (t : Ty) : M Unit := do
  -- (a family of subsets, `.fn a (.fn b .prop)`: the entries about maps between the two types,
  -- of which the families of subsets of the second are part)
  let t := match t with
    | .fn a (.fn b .prop) => match a, b with
      | .tvar _, .tvar _ => Ty.fn a b
      | _, _ => t
    | _ => t
  let .fn a b := t | pure ()
  let st ← get
  -- (also a category of the vocabulary that the article has named, `ensureCategory`)
  let bound (u : Ty) : Bool := match u with
    | .tvar _ => true
    | .tcon _ | .tapp _ _ => st.vocab.tyClasses.any fun e => e.1 == u
    | _ => false
  if !bound a then return
  if !(bound b || st.vocab.tyClasses.any fun e => e.1 == b) then return
  if st.tyMaps.any fun e => e.2.1 == a && e.2.2 == b then return
  let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
  let V := st.vocab
  let added : List Vocab.Added :=
    let maps := [V.mapsAt classes a b]
    -- (two modules over the same ring or field: the entries about the maps between them that
    -- name the scalars, a third type, are read with it)
    let scalars (t : Ty) : List Ty := (V.classesAt classes t).filterMap fun c => match c.conApp with
      | some (k, [s, _]) => if ((V.tycon? k).map (·.args)) == some [.par 1] then some s else none
      | _ => none
    -- (also the scalars of one of them alone: a family of vectors `ι → V` over `K`, a map
    -- from a field to a normed space over it)
    let common := ((scalars a) ++ (scalars b)).eraseDups.filter fun s => s != a && s != b
    let overScalars := common.map fun s =>
      V.addedFor V.generic [a, b, s] (V.classesAt classes a ++ V.classesAt classes b ++ V.classesAt classes s)
    -- (two maps from one type: the entries about a map that name a second map from its domain
    -- are read with the target of the other as the third type, `$f$ is monovarying with $g$`)
    let others := ((st.tyMaps.filter fun e => e.2.1 == a && e.2.2 != b).map (·.2.2)).eraseDups.filter fun c =>
      c != a && !common.contains c
    let fromOne := others.flatMap fun c =>
      let cl := V.classesAt classes a ++ V.classesAt classes b ++ V.classesAt classes c
      [V.addedFor V.generic [a, b, c] cl, V.addedFor V.generic [a, c, b] cl]
    -- (two maps one after the other, `$f\colon X\to Y$` and `$g\colon Y\to Z$`: the entries
    -- about a map that name a map from its target are read with the target of that map as the
    -- third type, `$f$ is exact before $g$`)
    let after := ((st.tyMaps.filter fun e => e.2.1 == b && e.2.2 != a && e.2.2 != b).map (·.2.2)).eraseDups.filter fun c =>
      !common.contains c && !others.contains c
    let afterThis := after.map fun c =>
      V.addedFor V.generic [a, b, c] (V.classesAt classes a ++ V.classesAt classes b ++ V.classesAt classes c)
    let before := ((st.tyMaps.filter fun e => e.2.2 == a && e.2.1 != a && e.2.1 != b).map (·.2.1)).eraseDups.filter fun z =>
      (match z with | .tvar _ => true | _ => false)
    let beforeThis := before.map fun z =>
      V.addedFor V.generic [z, a, b] (V.classesAt classes z ++ V.classesAt classes a ++ V.classesAt classes b)
    -- (a map and a matrix: the entries about a matrix that name a map of its coefficients or of
    -- its indices, with each other type as the third, `Vocab.pairMapsAt`)
    let matrices := V.pairMapsAt classes a b (List.range classes.length)
    -- (entries of four types, `Vocab.foursAt`: two maps between four types that the article
    -- binds, `$f\colon X\to Y$` and `$g\colon Z\to W$`, in both orders; and two maps from one
    -- type into two types over the same scalars, with the scalars as the fourth,
    -- `$m\colon I\to M$` and `$n\colon I\to N$` for two modules over `R`)
    let isT (u : Ty) : Bool := match u with | .tvar _ => true | _ => false
    let two : List (List Ty) := if a == b then [] else (st.tyMaps.flatMap fun e =>
      let c := e.2.1
      let d := e.2.2
      if isT c && c != a && c != b && d != a && d != b && c != d then [[c, d, a, b], [a, b, c, d]] else []).eraseDups
    let withScalars : List (List Ty) := others.flatMap fun c =>
      ((scalars b).filter fun s => (scalars c).contains s && s != a && s != b && s != c).flatMap fun s =>
        [[a, b, c, s], [a, c, b, s]]
    maps ++ overScalars ++ fromOne ++ afterThis ++ beforeThis ++ matrices ++ V.foursAt classes (two ++ withScalars)
  set { st with tyMaps := st.tyMaps ++ [(st.tyVars.length, a, b)], vocab := V.withAdded added }

/-- A family of maps from `a` to `b` indexed by `i` is read (`Let $(f_i)_{i\in I}$ be a family
of maps from $X$ to $Y$.`): the entries of the vocabulary written for three types, a family
`ι → X → α` of maps, are read at these three from here on (once for each triple). -/
def ensureMapFamily (i a b : Ty) : M Unit := do
  if (← get).tyMaps.any fun e => e.2.1 == Ty.fn i a && e.2.2 == b then return
  -- (a family of maps of a type to itself, `ι → X → X`: the entries about it are written for
  -- two types, the indices and the type, as the entries about the maps between these two)
  -- (and a family of real functions on a type, `ι → X → ℝ`: the entries about it are written
  -- for the indices and the type as well, the values being numbers)
  if a == b || b == .real then ensureMaps (.fn i a)
  let st ← get
  let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
  let V := st.vocab
  let added : List Vocab.Added :=
    let family := V.addedFor V.generic [i, a, b] (V.classesAt classes i ++ V.classesAt classes a ++ V.classesAt classes b)
    -- (a family of maps between types over the same scalars as its indices, a map of two
    -- arguments `E → F → G` of three modules over `R`: the entries of four types about it are
    -- read with the scalars as the fourth, `Vocab.foursAt`)
    let scalars (t : Ty) : List Ty := (V.classesAt classes t).filterMap fun c => match c.conApp with
      | some (k, [s, _]) => if ((V.tycon? k).map (·.args)) == some [.par 1] then some s else none
      | _ => none
    let ss := ((scalars i).filter fun s => (scalars a).contains s && (scalars b).contains s &&
      s != i && s != a && s != b).eraseDups
    [family] ++ V.foursAt classes (ss.map fun s => [i, a, b, s])
  set { st with tyMaps := st.tyMaps ++ [(st.tyVars.length, Ty.fn i a, b)], vocab := V.withAdded added }

/-- Two objects of sorts that the constructor `k` builds from two types are composed, the
second from `a` to `b` and the first from `b` to `c` (two functors `F\colon C\to D` and
`G\colon D\to E`, `G\circ F`): the entries of the vocabulary about such sorts (those whose types
name the constructor, `Generic.about`) written for three types are read at `[a, b, c]` from
here on (once; `genericAt` holds the triple as a mark that no type of objects is). A sort of one
category to itself takes part like any other (`a = b`), which the maps of `ensureMaps` do not. -/
def ensureBuiltTriple (k : Nat) (a b c : Ty) : M Unit := do
  let st ← get
  let mark : Ty := .fn a (.fn b (.fn c (.tcon k)))
  if st.genericAt.contains mark then return
  let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
  let V := st.vocab
  let D := V.addedFor (V.generic.pairPart k) [a, b, c]
    (V.classesAt classes a ++ V.classesAt classes b ++ V.classesAt classes c)
  set { st with genericAt := st.genericAt ++ [mark], vocab := V.withAdded [D] }

/-- The composition of the sorts that the constructor `k` builds from two types (`C ⥤ D`): the
constant of a method `\circ` of the vocabulary written for three types, on the sort of `(Q, R)`
with a second argument of the sort of `(P, Q)` and a value of the sort of `(P, R)` (functors:
first `F`, then `G`). -/
def builtCompositionOf (V : Vocab) (k : Nat) : Option Nat :=
  let s (a b : Ty) : Ty := .tapp (.tapp (.tcon k) a) b
  (V.generic.methods.find? fun m => m.op == .fn w!"\\circ" && m.ty == s (.par 1) (.par 2) &&
    (V.const? m.const).getD .prop == .fn (s (.par 1) (.par 2)) (.fn (s (.par 0) (.par 1)) (s (.par 0) (.par 2)))).map (·.const)

/-- `builtCompositionOf` in the vocabulary of the article. -/
def builtComposition (k : Nat) : M (Option Nat) := do
  pure (builtCompositionOf (← get).vocab k)

/-- An object of a sort that the constructor `k` builds from two types of the article is read (a
functor `$F\colon C\to D$`, the composite `G\circ F`): the entries of the two types are read at
them (`ensureMaps`, as for a map between them), and where the vocabulary says that the sort has a
class (a constant of the role `built class`, whose type is the class at the sort and whose meaning
is Lean's instance: the functors between two categories are a category, Mathlib's
`Functor.category`), the entries of one type are read at the sort with that class (its morphisms,
the natural transformations; `genericAt` holds the sort once it is read). Only of a constructor
with a composition (`builtComposition`).

A sort of the vocabulary that no type of the article builds (`.tcon k`: the schemes, a large
category whose objects live in a higher universe) is read in the same way where a constant of the
role `built class` gives it a class: the entries of one type are read at it with that class (its
morphisms, the words about morphisms of a category). -/
def ensureBuiltSort (t : Ty) : M Unit := do
  if let .tcon k := t then
    let st ← get
    if st.genericAt.contains t then return
    let V := st.vocab
    let cls : List Ty := (V.roles.filter fun (r, _) => r == w!"built class").filterMap fun (_, i) =>
      match (V.const? i).getD .prop with
      | .tapp c (.tcon k') => if k' == k then some (.tapp c t) else none
      | _ => none
    if cls.isEmpty then return
    set { st with genericAt := st.genericAt ++ [t], vocab := V.instancesAt t cls }
    return
  -- (a sort of one type of the article, the cochain complexes in a category `C`: the classes that
  -- the vocabulary's `built class` constants give it, each where `C` has the classes that the
  -- constant needs; the entries of one type are read at the sort with them, once)
  if let .tapp (.tcon k) (.tvar c) := t then
    let st ← get
    if st.genericAt.contains t then return
    let V := st.vocab
    let have_ : List Ty := ((st.tyVars[c]?).map (·.2)).getD []
    let cls : List Ty := (V.roles.filter fun (r, _) => r == w!"built class").filterMap fun (_, i) =>
      match (V.const? i).getD .prop with
      | .tapp cl (.tapp (.tcon k') (.par 0)) =>
        if k' == k && (V.needs i).all (fun x => V.givesClass have_ (x.instPars [.tvar c])) then
          some (.tapp cl t)
        else none
      | _ => none
    if cls.isEmpty then return
    set { st with genericAt := st.genericAt ++ [t], vocab := V.instancesAt t cls }
    return
  let .tapp (.tapp (.tcon k) a) b := t | return
  -- (the two are types of the article, or categories of the vocabulary that it has named)
  let named := (← get).vocab.tyClasses
  let ok (u : Ty) : Bool := match u with
    | .tvar _ => true
    | .tcon _ | .tapp _ _ => named.any fun e => e.1 == u
    | _ => false
  unless ok a && ok b do return
  if (← builtComposition k).isNone then return
  ensureMaps (.fn a b)
  let st ← get
  if st.genericAt.contains t then return
  let V := st.vocab
  let cls : List Ty := (V.roles.filter fun (r, _) => r == w!"built class").filterMap fun (_, i) =>
    match (V.const? i).getD .prop with
    | .tapp c (.tapp (.tapp (.tcon k') (.par 0)) (.par 1)) => if k' == k then some (.tapp c t) else none
    | _ => none
  set { st with genericAt := st.genericAt ++ [t] }
  if cls.isEmpty then return
  let st ← get
  set { st with vocab := st.vocab.instancesAt t cls }

/-- The name of a category of the vocabulary in a formula (`Doc.CategoryNames`, for `the category of
topological spaces`, `the category of cochain complexes in $C$`): the number of the constructor
of its sort, and the letter of the complement, if any. No name of an article, since a command of
LaTeX has no `@`. -/
def categoryName (k : Nat) (x : Option Codes) : Codes :=
  w!"\\@C" ++ (Nat.toDigits 10 k).map Char.toNat ++ (match x with | some x => 40 :: x | none => [])

/-- The constructor of the sort and the letter of `categoryName`. -/
def categoryOfName (n : Codes) : Option (Nat × Option Codes) :=
  match n with
  | 92 :: 64 :: 67 :: r =>
    let ds := r.takeWhile (· != 40)
    if ds.isEmpty || !(ds.all fun d => 48 ≤ d && d ≤ 57) then none else
    some (ds.foldl (fun m d => 10 * m + (d - 48)) 0, match r.drop ds.length with
      | _ :: x => some x
      | [] => none)
  | _ => none

/-- The classes that the constants of the role `built class` give the sort `t`: of a sort that no type
of the article builds (`.tcon k`), and of a sort of one type of the article (`.tapp (.tcon k) u`)
where `u` has the classes `have_` that the constant needs. -/
def builtClassesOf (V : Vocab) (t : Ty) (have_ : List Ty) : List Ty :=
  (V.roles.filter fun (r, _) => r == w!"built class").filterMap fun (_, i) =>
    match (V.const? i).getD .prop, t with
    | .tapp c (.tcon k'), .tcon k => if k' == k then some (.tapp c t) else none
    | .tapp c (.tapp (.tcon k') (.par 0)), .tapp (.tcon k) u =>
      if k' == k && (V.needs i).all (fun x => V.givesClass have_ (x.instPars [u])) then some (.tapp c t) else none
    | _, _ => none

/-- The classes that a category has in the vocabulary: those that the constructor of the functors
asks of its two types (the role `functor op` names a constant about functors). -/
def categoryClasses : M (List Nat) := do
  let V := (← get).vocab
  pure (((V.role? w!"functor op").bind fun i => match (V.const? i).getD .prop with
    | .fn (.tapp (.tapp (.tcon k) _) _) _ => (V.tycon? k).map (·.argNeeds)
    | _ => none).getD [])

/-- Is the sort that the constructor `k` builds a category of the vocabulary: a constant of the role
`built class` gives it the class of a category? -/
def isCategorySort (V : Vocab) (cat : List Nat) (k : Nat) : Bool :=
  !cat.isEmpty && cat.all fun c => V.roles.any fun (r, i) => r == w!"built class" &&
    match (V.const? i).getD .prop with
    | .tapp (.tcon c') (.tcon k') => c == c' && k == k'
    | .tapp (.tcon c') (.tapp (.tcon k') (.par 0)) => c == c' && k == k'
    | _ => false

/-- A sentence names the sort `t` as a category: its classes are those of a type of the article from
here on (`Vocab.classesAt`), so that the entries about two types are read at it and another type
where a signature or a phrase names the two (`ensureMaps`), and at no other pair; the entries of
one type are read at it (`ensureBuiltSort`). Refused where it is no category, the modules over a
set. -/
def ensureCategory (t : Ty) : M Unit := do
  let st ← get
  if st.vocab.tyClasses.any fun e => e.1 == t then return
  let have_ : List Ty := match t with
    | .tapp _ u => st.vocab.classesAt (st.tyVars.map (·.2)) u
    | _ => []
  let cls := builtClassesOf st.vocab t have_
  let cat ← categoryClasses
  if cat.isEmpty || !(cat.all fun c => cls.contains (.tapp (.tcon c) t)) then
    fail E.finding w!"the category that this sentence names is one only over a type with more structure than the article gives it"
  ensureBuiltSort t
  modify fun st => { st with vocab := { st.vocab with tyClasses := st.vocab.tyClasses ++ [(t, cls)] } }

/-- The sort that `categoryName` names in the scope: a category of the vocabulary. -/
def categorySort (sc : Scope) (n : Codes) : M (Option Ty) := do
  let some (k, x?) := categoryOfName n | return none
  let t ← match x? with
    | none => pure (Ty.tcon k)
    | some x =>
      let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
      match lookupLocal sc x <|> lookupLocal env x with
      | some (_, .kind j) => pure (Ty.tapp (.tcon k) (.tvar j))
      | _ => fail E.finding (w!"$" ++ x ++ w!"$ is no type that the article binds")
  ensureCategory t
  pure (some t)

/-- A type `t` is bound with a class that names two other types (`SlashAction β G α`, said `over
$G$ and over $W$`): the entries of the vocabulary written for three types are read at the
type, the first of the other two and the second, `[t, s, w]`, from here on (once). -/
def ensureOverTwo (t s w : Ty) : M Unit := do
  let st ← get
  let mark : Ty := .fn t (.fn s w)
  if st.tyMaps.any fun e => e.2.1 == mark && e.2.2 == Ty.prop then return
  let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
  let V := st.vocab
  let V := V.instancesFor [t, s, w] (V.classesAt classes t ++ V.classesAt classes s ++ V.classesAt classes w)
  set { st with tyMaps := st.tyMaps ++ [(st.tyVars.length, mark, Ty.prop)], vocab := V }

/-- The section of a convention of the running text that holds to the end of the article
(`Throughout, $K$ denotes a field.`): every section. -/
def everySection : Nat := 1000000000

/-- The number of an environment that is never the current one: what is moved into it is out of sight. -/
def noEnv : Nat := 1999999999

/-- The variables that the running text has fixed and that are in force in the section
`sec`: those of the section, and those of a convention of the whole article. The latest
comes first. -/
def _root_.Leanify.St.fixedAt (st : St) (sec : Nat) : List BindInfo :=
  (st.fixed.filter fun (s, _) => s == sec || s == everySection).map (·.2)

/-! What the introduction of a letter says of it, beside its type and its condition, is kept in tables, by the environment of the
sentence and the letter: the domain of a map (`sigDoms`), the complement of a noun (`complements`), a sequence (`infSeqs`), … -/

/-- The environment of what the running text says of the letters that it has bound in the section `sec`. -/
def textEnv (sec : Nat) : Nat := 2000000000 + sec

/-- A table with the entry `x`, in place of the one about its letter in its environment. -/
def putEntry {α : Type} (x : Nat × Codes × α) (l : List (Nat × Codes × α)) : List (Nat × Codes × α) :=
  x :: l.filter fun y => !(y.1 == x.1 && y.2.1 == x.2.1)

/-- The entries of a table about the letters `names` in the environment `e`, made in the environment `e'` too, in place of those there. -/
def alsoIn {α : Type} (e e' : Nat) (names : List Codes) (l : List (Nat × Codes × α)) : List (Nat × Codes × α) :=
  (l.filter fun x => x.1 == e && names.contains x.2.1).map (fun x => (e', x.2)) ++
    l.filter fun x => !(x.1 == e' && names.contains x.2.1)

/-- What is said of the letters `names` in the environment `e`, said in the environment `e'`. -/
def _root_.Leanify.St.sayAlso (st : St) (e e' : Nat) (names : List Codes) : St :=
  if names.isEmpty then st else
  { st with
    sigDoms := alsoIn e e' names st.sigDoms
    argDoms := alsoIn e e' names st.argDoms
    complements := alsoIn e e' names st.complements
    origins := alsoIn e e' names st.origins
    ringParts := alsoIn e e' names st.ringParts
    objSigs := alsoIn e e' names st.objSigs
    objParts := alsoIn e e' names st.objParts
    families := alsoIn e e' names st.families
    seqIndex := alsoIn e e' names st.seqIndex
    infSeqs := (alsoIn e e' names (st.infSeqs.map fun x => (x.1, x.2, ()))).map fun x => (x.1, x.2.1)
    polys := (alsoIn e e' names (st.polys.map fun x => (x.1, x.2, ()))).map fun x => (x.1, x.2.1)
    laws := (alsoIn e e' names (st.laws.map fun x => (x.1, x.2, ()))).map fun x => (x.1, x.2.1) }

/-- Nothing is said of any letter in the environment `e`. -/
def _root_.Leanify.St.sayNothing (st : St) (e : Nat) : St :=
  { st with
    sigDoms := st.sigDoms.filter (·.1 != e)
    argDoms := st.argDoms.filter (·.1 != e)
    complements := st.complements.filter (·.1 != e)
    origins := st.origins.filter (·.1 != e)
    ringParts := st.ringParts.filter (·.1 != e)
    objSigs := st.objSigs.filter (·.1 != e)
    objParts := st.objParts.filter (·.1 != e)
    families := st.families.filter (·.1 != e)
    seqIndex := st.seqIndex.filter (·.1 != e)
    infSeqs := st.infSeqs.filter (·.1 != e)
    polys := st.polys.filter (·.1 != e)
    laws := st.laws.filter (·.1 != e) }

/-- The section in which the running text has bound the letter `n` that is in force in the section `sec`. -/
def _root_.Leanify.St.sectionOf (st : St) (sec : Nat) (n : Codes) : Option Nat :=
  (st.fixed.find? fun (s, b) => (s == sec || s == everySection) && b.name == n).map (·.1)

/-- What the running text says of its letters `names` that are in force in the section `sec`, said in the environment `e`. -/
def _root_.Leanify.St.sayOfText (st : St) (sec e : Nat) (names : List Codes) : St :=
  let own (s : Nat) : List Codes := names.filter fun n => st.sectionOf sec n == some s
  let st1 := st.sayAlso (textEnv sec) e (own sec)
  let st2 := if sec == everySection then st1 else st1.sayAlso (textEnv everySection) e (own everySection)
  let lists := names.filterMap fun n => do
    let s ← st.sectionOf sec n
    let (_, _, lo, hi) ← st.textSeqs.find? fun x => x.1 == textEnv s && x.2.1 == n
    some (n, lo, hi)
  if lists.isEmpty then st2 else
  { st2 with seqs := lists ++ st2.seqs.filter fun e => !(lists.any (·.1 == e.1)) }

/-- Whether the running text says something of its letter `n`, beside its type and its condition. -/
def _root_.Leanify.St.saysOf (st : St) (sec : Nat) (n : Codes) : Bool := match st.sectionOf sec n with
  | none => false
  | some s =>
    let e := textEnv s
    st.sigDoms.any (fun x => x.1 == e && x.2.1 == n) || st.argDoms.any (fun x => x.1 == e && x.2.1 == n) ||
      st.complements.any (fun x => x.1 == e && x.2.1 == n) || st.objSigs.any (fun x => x.1 == e && x.2.1 == n) ||
      st.objParts.any (fun x => x.1 == e && x.2.1 == n) || st.families.any (fun x => x.1 == e && x.2.1 == n) ||
      st.infSeqs.any (fun x => x.1 == e && x.2 == n) || st.polys.any (fun x => x.1 == e && x.2 == n) ||
      st.laws.any (fun x => x.1 == e && x.2 == n) ||
      st.textSeqs.any (fun x => x.1 == e && x.2.1 == n)

/-- The classes of a type that the article binds. -/
def classesOf (n : Nat) : M (List Ty) := do
  pure ((((← get).tyVars[n]?).map (·.2)).getD [])

/-- A type that the article binds as the domain of a set of objects (the class of the
vocabulary's inclusion, `Vocab.constIncl`): the inclusion constant, and the type of the
objects. -/
def domainOf (k : Nat) : M (Option (Nat × Ty)) := do
  let V := (← get).vocab
  let some i := V.role? w!"inclusion" | return none
  let some c := ((V.needs i).head?.bind (·.conApp)).map (·.1) | return none
  for cl in ← classesOf k do
    if let some (c', [s, _]) := cl.conApp then
      if c' == c then return some (i, s)
  return none

/-- The hypotheses that say of a domain (the type number `k`) that its structures are those
from the type of its objects (`inducedOnDomain`): for each class that it was bound with
beside the inclusion's, the class and the constant of that class at the inclusion. -/
def domainInduced (k : Nat) : M (List Tm) := do
  let some (ci, tx) ← domainOf k | return []
  let V := (← get).vocab
  let cls ← classesOf k
  let mut out : List Tm := []
  for ((r, i) : Codes × Nat) in V.roles do
    if r == w!"induced" || r == w!"induced carrier" then
      if let [c0, _] := V.needs i then
        let c := c0.instPars [.tvar k]
        if cls.contains c then
          out := out ++ [Tm.inst c, .app (.constAt i [.tvar k, tx]) (.constAt ci [.tvar k, tx])]
  pure out

/-- The constants of a product of two types, by their roles in the vocabulary
(`Vocab.constIncl`): the two projections, the pairing, and the statement that the three
make the type the product. -/
def pairConsts : M (Option (Nat × Nat × Nat × Nat)) := do
  let V := (← get).vocab
  let at_ (r : Codes) : Option Nat := V.role? r
  pure (do some (← at_ w!"first", ← at_ w!"second", ← at_ w!"pair", ← at_ w!"product"))

/-- A product `p` of the types `a` and `b` is bound: the entries of the vocabulary written for
four types about it (`Vocab.productFourEntries`: one of their constants needs the class of
the product at the three) are read at the product, its two factors and each other type `s`
that the article has bound before (and the real and the complex numbers), `[p, a, b, s]`:
two matrices over `s` indexed by the two factors and their Kronecker product indexed by the
pairs, a matrix whose rows and columns are the two factors and the vector of its entries,
two maps of `s` into the factors and the map into the pairs. Only those entries are looked
at, each where its constants find their classes (`Vocab.productFoursAt`). -/
def ensureProductFours (p a b : Ty) : M Unit := do
  let some (cF, _, _, _) ← pairConsts | return
  let st ← get
  let V := st.vocab
  let some tc := ((V.needs cF).head?.bind (·.conApp)).map (·.1) | return
  let pc : Ty := .tapp (.tapp (.tapp (.tcon tc) (.par 1)) (.par 2)) (.par 0)
  let ss := ((List.range st.tyVars.length).map Ty.tvar ++ V.tyClasses.map (·.1)).filter fun s =>
    s != p && s != a && s != b
  if ss.isEmpty then return
  -- (and each product `s` of two types `c` and `d` that the article has bound before, read with
  -- the new product as its fourth type, `[s, c, d, p]`: the swap functor of `C × D` into `D × C`
  -- whichever of the two the article binds first)
  let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
  let rs : List (List Ty) := ss.filterMap fun s => match s with
    | .tvar k => (classes.getD k []).findSome? fun cl => match cl.conApp with
      | some (c', [c, d, _]) => if c' == tc && c != p && d != p then some [s, c, d, p] else none
      | _ => none
    | _ => none
  set { st with vocab := V.withAdded (V.productFoursAt classes pc (ss.map (fun s => [p, a, b, s]) ++ rs)) }

/-- The structures that the product of the types `ta` and `tb` has from them: each as its
class at the new type (`par 0`), with the constant that says so of the projections, and
whether the constant is said of the two together (`Vocab.constIncl`, the role `product
structure`: the product topology) or of each (the role `induced carrier`: a homomorphism;
the operations of two groups or two rings in each component). A structure that the
vocabulary names no such constant for is not one of the product (a distance: the article
says which). A class that another of them gives is not a second structure. -/
def inducedOnProduct (ta tb : Ty) : M (List (Ty × Nat × Bool)) := do
  let st ← get
  let V := st.vocab
  let classes := st.tyVars.map (·.2)
  let has (t : Ty) (c : Ty) : Bool := V.givesClass (V.classesAt classes t) c
  let cands : List (Ty × Nat × Bool) := V.roles.filterMap fun ((r, i) : Codes × Nat) =>
    match r == w!"product structure", r == w!"induced carrier", V.needs i with
    | true, _, [c0, c1, c2] =>
      if has ta (c1.instPars [.par 0, ta, tb]) && has tb (c2.instPars [.par 0, ta, tb]) then some (c0, i, true) else none
    | _, true, [c0, c1] =>
      (match c0.conApp, c1.conApp with
      | some (c, [.par 0]), some (c', [.par 1]) =>
        if c == c' && has ta (c1.instPars [.par 0, ta]) && has tb (c1.instPars [.par 0, tb]) then some (c0, i, false) else none
      | _, _ => none)
    | _, _, _ => none
  pure (cands.filter fun (c, _, _) => !cands.any fun (d, _, _) => d != c && V.givesClass [d] c)

/-- The type number `k` that the article binds, as the product of two types (a type with the
class of the vocabulary's projections): the two types. -/
def pairsOf (k : Nat) : M (Option (Ty × Ty)) := do
  let V := (← get).vocab
  let some (i, _) ← pairConsts | return none
  let some c := ((V.needs i).head?.bind (·.conApp)).map (·.1) | return none
  for cl in ← classesOf k do
    if let some (c', [a, b, _]) := cl.conApp then
      if c' == c then return some (a, b)
  return none

/-- The product of the types `a` and `b` that the scope has bound (a binder of the scope, or
of the result), if any. -/
def productIn (sc : Scope) (a b : Ty) : M (Option Nat) := do
  let ks : List Nat := (sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none) ++
    ((← get).envBinders.filterMap fun b => match b.ty with | .kind k => some k | _ => none)
  for k in ks do
    if (← pairsOf k) == some (a, b) then return some k
  return none

/-- The constants of a tensor product of two modules over a commutative ring, by their roles in
the vocabulary (`Vocab.constIncl`): the statement that a type is the tensor product (`tensor`,
of the types `[T, R, M, N]`: the tensor product, the ring, the two modules), and the pure
tensor `m ⊗ n` of two elements (`tmul`). -/
def tensorConsts : M (Option (Nat × Nat)) := do
  let V := (← get).vocab
  let at_ (r : Codes) : Option Nat := V.role? r
  pure (do some (← at_ w!"tensor", ← at_ w!"tmul"))

/-- The class of the tensor products: the last class that the statement of the role `tensor`
needs (`Leanify.Types.MNTensorOf R M N T`). -/
def tensorClass : M (Option Nat) := do
  let some (cT, _) ← tensorConsts | return none
  let V := (← get).vocab
  pure (((V.needs cT).getLast?).bind fun c => c.conApp.map (·.1))

/-- The type number `k` that the article binds, as the tensor product of two modules
(`Doc.newTensor`): its ring and its two factors. -/
def tensorOf (k : Nat) : M (Option (Ty × Ty × Ty)) := do
  let some tc ← tensorClass | return none
  for cl in ← classesOf k do
    if let some (c', [r, m, n, .tvar k']) := cl.conApp then
      if c' == tc && k' == k then return some (r, m, n)
  return none

/-- The tensor product of the modules `m` and `n` over the ring `r` (over the one ring of the
tensor products of the two that are bound, where `r` is none) that the scope has bound (a
binder of the scope, or of the result), with its ring; none where there is none, or where
several rings would do. -/
def tensorIn (sc : Scope) (r : Option Ty) (m n : Ty) : M (Option (Nat × Ty)) := do
  let ks : List Nat := (sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none) ++
    ((← get).envBinders.filterMap fun b => match b.ty with | .kind k => some k | _ => none)
  let mut found : List (Nat × Ty) := []
  for k in ks do
    if let some (r', m', n') ← tensorOf k then
      if m' == m && n' == n && (r.isNone || r == some r') && !found.any (·.1 == k) then
        found := found ++ [(k, r')]
  match found with
  | [one] => pure (some one)
  | _ => pure none

/-- Whether the types `m` and `n` are modules over the type `r` as the tensor products of the
vocabulary ask (the classes that the statement of the role `tensor` needs of the ring and of the
two factors, `[T, R, M, N]`): of the ring, the ones it asks of `par 1` alone; of a factor, the
ones it asks of `par 2` with `par 1`, or the factor is the ring itself (a commutative ring is a
module over itself, Mathlib `Semiring.toModule`). -/
def tensorFactorsOk (r m n : Ty) : M Bool := do
  let some (cT, _) ← tensorConsts | return false
  let st ← get
  let V := st.vocab
  let classes := st.tyVars.map (·.2)
  let ns := V.needs cT
  let only (c : Ty) (ks : List Nat) : Bool :=
    (List.range 4).all fun j => !c.hasParAt j || ks.contains j
  let ringNeeds := ns.filter fun c => c.hasParAt 1 && only c [1]
  let factorNeeds := ns.filter fun c => c.hasParAt 2 && only c [1, 2]
  let ringOk := ringNeeds.all fun c => V.givesClass (V.classesAt classes r) (c.instPars [.par 0, r])
  let factorOk (f : Ty) : Bool := f == r ||
    factorNeeds.all fun c => V.givesClass (V.classesAt classes r ++ V.classesAt classes f) (c.instPars [.par 0, r, f])
  pure (ringOk && factorOk m && factorOk n && r.bound && m.bound && n.bound)

/-- The rings over which the type `f` is a module as the tensor products ask (`tensorFactorsOk`),
among the types that the article binds; of a ring, itself among them. -/
def tensorRingsOf (f : Ty) : M (List Ty) := do
  let st ← get
  let .tvar kf := f | return []
  let cls ← classesOf kf
  let rs := (List.range st.tyVars.length).map Ty.tvar
  rs.filterM fun r => do
    if r == f then tensorFactorsOk r f f
    else
      -- (the rings that the classes of `f` name: a class of `f` over `r`)
      let named := cls.any fun c => match c.conApp with
        | some (_, [r', f']) => r' == r && f' == f
        | _ => false
      if named then tensorFactorsOk r f f else pure false

/-- The entries of the vocabulary about tensor products (`Vocab.tensorsAt`), read where the
tensor product `k` is bound: at `[T, R, M, N]` (the tensor product, its ring and its two
factors), and with each tensor product `U` over the same ring bound before it, and with itself,
at the tuples that the entries about two tensor products are written for: `[X, Y, R, M, N]`
(`M ⊗ N` and another, `N ⊗ M`), `[X, Y, R, M, N, M']` (`M ⊗ N` and `M' ⊗ N`), `[X, Y, R, M, N,
N']` (`M ⊗ N` and `M ⊗ N'`), `[X, Y, R, M, N, M', N']`, for the two orders of `T` and `U`. An
entry is read where its constants find their classes (the class of each tensor product at its
own factors), so that only the tensor products whose factors fit are tied. -/
def ensureTensorEntries (k : Nat) : M Unit := do
  let some tc ← tensorClass | return
  let some (r, m, n) ← tensorOf k | return
  let mut others : List (Nat × Ty × Ty) := []
  for j in List.range ((← get).tyVars.length) do
    if let some (r', m', n') ← tensorOf j then
      if r' == r then others := others ++ [(j, m', n')]
  let T := Ty.tvar k
  let two (X Y mx nx my ny : Ty) : List (List Ty) :=
    [[X, Y, r, mx, nx], [X, Y, r, mx, nx, my], [X, Y, r, mx, nx, ny], [X, Y, r, mx, nx, my, ny]]
  let tuples : List (List Ty) := [[T, r, m, n]] ++ others.flatMap fun (j, m', n') =>
    two T (.tvar j) m n m' n' ++ (if j == k then [] else two (.tvar j) T m' n' m n)
  -- (tensor products of three modules: `X` a tensor product with the factors `M`, `N`, `P` in this
  -- order, one of its two factors a tensor product `A` over the same ring (`(M ⊗ N) ⊗ P`, `A = M ⊗ N`,
  -- or `M ⊗ (N ⊗ P)`, `A = N ⊗ P`), and a tensor product `Y` with a factor `B` that is a tensor
  -- product over the same ring, at `[X, Y, R, M, N, P, A, B]`, with `k` as `X` or as `Y`: the entries
  -- about three factors (`TensorProduct.assoc`, `leftComm`, `rightComm`) are read where their classes
  -- fit)
  let shapes (mx nx : Ty) : M (List (List Ty)) := do
    let mut out : List (List Ty) := []
    if let .tvar a := mx then
      if let some (r', m', n') ← tensorOf a then
        if r' == r then out := out ++ [[m', n', nx, mx]]
    if let .tvar a := nx then
      if let some (r', n', p') ← tensorOf a then
        if r' == r then out := out ++ [[mx, n', p', nx]]
    pure out
  let inner (my ny : Ty) : M (List Ty) := do
    let mut out : List Ty := []
    for f in [my, ny] do
      if let .tvar a := f then
        if let some (r', _, _) ← tensorOf a then
          if r' == r then out := out ++ [f]
    pure out
  let mut three : List (List Ty) := []
  for (j, m', n') in others do
    let pairs : List ((Nat × Ty × Ty) × (Nat × Ty × Ty)) :=
      if j == k then [((k, m, n), (k, m, n))] else [((k, m, n), (j, m', n')), ((j, m', n'), (k, m, n))]
    for ((x, mx, nx), (y, my, ny)) in pairs do
      for sh in ← shapes mx nx do
        for bb in ← inner my ny do
          three := three ++ [[Ty.tvar x, Ty.tvar y, r] ++ sh ++ [bb]]
  let tuples := tuples ++ three
  let st ← get
  let classes := st.tyVars.map (·.2)
  set { st with vocab := st.vocab.withAdded (st.vocab.tensorsAt classes tc tuples.eraseDups) }

/-- The constants of the opposite of a category, by their roles in the vocabulary
(`Vocab.constIncl`): the object `op X` of an object, the object `unop Y` of an object of the
opposite, the statement that a type is the opposite (`opposite`), the morphisms `f.op` and
`g.unop`, and the functor `F.op` between the opposites. -/
def oppositeConsts : M (Option (Nat × Nat × Nat × Nat × Nat × Nat)) := do
  let V := (← get).vocab
  let at_ (r : Codes) : Option Nat := V.role? r
  pure (do some (← at_ w!"op", ← at_ w!"unop", ← at_ w!"opposite", ← at_ w!"hom op", ← at_ w!"hom unop", ← at_ w!"functor op"))

/-- The class that says of a type that it is the opposite of a category (the one that the
statement of the role `opposite` needs at `[par 1, par 0]`). -/
def oppositeClass : M (Option Nat) := do
  let some (_, _, cH, _, _, _) ← oppositeConsts | return none
  let V := (← get).vocab
  pure ((V.needs cH).findSome? fun c => match c.conApp with
    | some (k, [.par 1, .par 0]) => some k
    | _ => none)

/-- The type of the article that the scope has bound as the opposite of the category `c`
(`Doc.newOpposite`), if any. -/
def oppositeIn (sc : Scope) (c : Ty) : M (Option Nat) := do
  let some oc ← oppositeClass | return none
  let ks : List Nat := (sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none) ++
    ((← get).envBinders.filterMap fun b => match b.ty with | .kind k => some k | _ => none)
  for k in ks do
    if (← classesOf k).any (fun cl => cl.conApp == some (oc, [c, .tvar k])) then return some k
  return none

/-- The category whose opposite the type number `k` is, if it is one. -/
def oppositeOf (k : Nat) : M (Option Ty) := do
  let some oc ← oppositeClass | return none
  pure ((← classesOf k).findSome? fun cl => match cl.conApp with
    | some (c, [a, .tvar k']) => if c == oc && k' == k then some a else none
    | _ => none)

/-- The constant of the role `sigma`: the statement that a type with a map into a type `X` and
an index map into a type `I` is the disjoint union `⊔ A_i` of a family of subsets of `X`
(`Doc.newSigma`); and the constant of the role `sigma value`, that map. -/
def sigmaConsts : M (Option (Nat × Nat)) := do
  let V := (← get).vocab
  let at_ (r : Codes) : Option Nat := V.role? r
  pure (do some (← at_ w!"sigma", ← at_ w!"sigma value"))

/-- The name of the type that `$\bigsqcup_{i\in I}A_i$` binds (`Doc.newSigma`), of the family
`A` over the indices `I`: no letter of an article. -/
def sigmaName (a i : Codes) : Codes := w!"\\@U" ++ a ++ w!"_{" ++ i ++ w!"}"

/-- The family and the index type of `$\bigsqcup_{i\in I}A_i$`: the letters `A` and `I`, where
the formula is the disjoint union of a family letter over its index letter. -/
def sigmaParts (m : MT) : Option (Codes × Codes) :=
  match m with
  | .app (.id h) [.id v, .text tx, .id i, .sub (.id a) (.id v')] =>
    if h == w!"@bigsqcup" && tx == w!"in" && v == v' then some (a, i) else none
  | _ => none

/-- The type that the scope (a binder of the scope, or of the result) has bound as the disjoint
union of the family `a` over `i` (`Doc.newSigma`), by its name. -/
def sigmaIn (sc : Scope) (a i : Codes) : M (Option Nat) := do
  let st ← get
  let ks : List Nat := (sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none) ++
    (st.envBinders.filterMap fun b => match b.ty with | .kind k => some k | _ => none)
  pure (ks.find? fun k => ((st.tyVars[k]?).map (·.1)) == some (sigmaName a i))

/-- The constant of the role `functor category` in the vocabulary (`Vocab.constIncl`): the
statement that a type is the category of the functors from one category to another
(`$\mathrm{Fun}(D,E)$`, `Doc.newFunctorCat`). -/
def functorCatConst : M (Option Nat) := do
  pure ((← get).vocab.role? w!"functor category")

/-- The class that says of a type that it is the category of the functors from one category to
another (the one that the statement of the role `functor category` needs at `[par 1, par 2,
par 0]`). -/
def functorCatClass : M (Option Nat) := do
  let some cH ← functorCatConst | return none
  let V := (← get).vocab
  pure ((V.needs cH).findSome? fun c => match c.conApp with
    | some (k, [.par 1, .par 2, .par 0]) => some k
    | _ => none)

/-- The type of the article that the scope has bound as the category of the functors from `d`
to `e` (`Doc.newFunctorCat`), if any. -/
def functorCatIn (sc : Scope) (d e : Ty) : M (Option Nat) := do
  let some fc ← functorCatClass | return none
  let ks : List Nat := (sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none) ++
    ((← get).envBinders.filterMap fun b => match b.ty with | .kind k => some k | _ => none)
  for k in ks do
    if (← classesOf k).any (fun cl => cl.conApp == some (fc, [d, e, .tvar k])) then return some k
  return none

/-- The entries of the vocabulary whose constants need the class `fc` of a type that the reading
builds from two others (a category of functors, a product category), read at `[o, d, e]`, and at
`[o, d]` where `d` is `e` (a functor of a category into its own functors, `C ⥤ (C ⥤ C)`). Once
for each triple (`genericAt` holds it). Only these entries, so that the vocabulary of an article
without such a type is as it was. -/
def ensureClassEntries (fc : Nat) (o d e : Ty) : M Unit := do
  let st ← get
  let mark : Ty := .fn o (.fn d (.fn e (.tcon fc)))
  if st.genericAt.contains mark then return
  let V := st.vocab
  let isFc (c : Ty) : Bool := (c.conApp.map (·.1)) == some fc
  let need (t : Tm) : Bool := (V.needsOf t).any isFc
  let needC (i : Nat) : Bool := (V.needs i).any isFc
  let G := V.generic
  let P : Generic := G.keep (fun a => need a.pred) (fun n => need n.pred || (n.arg.any fun a => need a.2.2))
    (fun m => need m.pred) (fun n => need n.value) (fun m => needC m.const) (Vocab.mayNeed fc)
  let classes := st.tyVars.map fun (x : Codes × List Ty) => x.2
  let cl := V.classesAt classes o ++ V.classesAt classes d ++ V.classesAt classes e
  let D := [V.addedFor P [o, d, e] cl] ++ if d == e then [V.addedFor P [o, d] cl] else []
  set { st with genericAt := st.genericAt ++ [mark], vocab := V.withAdded D }

/-- The entries of the vocabulary about the category `o` of the functors from `d` to `e`: those
whose constants need the class of such a category (`functorCatClass`, `ensureClassEntries`). -/
def ensureFunctorCatEntries (o d e : Ty) : M Unit := do
  let some fc ← functorCatClass | return
  ensureClassEntries fc o d e
  -- (and those of four types, at `[o, d, e, s]` for each other type `s` that the article has
  -- bound: a functor of two variables from a third category, `C₁ ⥤ Fun(C₂, E)`; the functors of
  -- `Fun(C, D)` that preserve the limits of a diagram `J ⥤ C`. Once for each quadruple, and only
  -- the entries in which `par 3` occurs, so that a vocabulary without them is as it was)
  let st ← get
  let V := st.vocab
  let isFc (c : Ty) : Bool := (c.conApp.map (·.1)) == some fc
  let need (t : Tm) : Bool := (V.needsOf t).any isFc
  let h : Ty → Bool := Ty.hasParAt 3
  let G := V.generic
  let P : Generic := G.keep (fun a => need a.pred && (h a.ty || a.pred.anyTy h))
    (fun n => need n.pred && (h n.ty || n.pred.anyTy h)) (fun m => need m.pred && (h m.ty || m.pred.anyTy h))
    (fun n => need n.value && (h n.ty || n.value.anyTy h)) (fun _ => false)
    (fun e => Vocab.mayNeed fc e && Vocab.mayBeFour e)
  if P.nouns.isEmpty && P.mods.isEmpty && P.adjectives.isEmpty && P.notions.isEmpty then return
  let classes := st.tyVars.map fun (x : Codes × List Ty) => x.2
  let ss := ((List.range st.tyVars.length).map Ty.tvar).filter fun s =>
    s != o && s != d && s != e && !st.genericAt.contains (.fn o (.fn d (.fn e (.fn s (.tcon fc)))))
  if ss.isEmpty then return
  let D := ss.map fun s =>
    V.addedFor P [o, d, e, s] (V.classesAt classes o ++ V.classesAt classes d ++ V.classesAt classes e ++
      V.classesAt classes s)
  set { st with genericAt := st.genericAt ++ ss.map (fun s => Ty.fn o (.fn d (.fn e (.fn s (.tcon fc))))),
                vocab := V.withAdded D }

/-- The constant of the role `product category` in the vocabulary (`Vocab.constIncl`): the
statement that a product of two categories (`$C\times D$`, `Doc.newProduct`) is their product
category, said of its two projections. -/
def prodCatConst : M (Option Nat) := do
  pure ((← get).vocab.role? w!"product category")

/-- The class that says of a type that it is the product category of two categories (the one that
the statement of the role `product category` needs at `[par 1, par 2, par 0]`). -/
def prodCatClass : M (Option Nat) := do
  let some cH ← prodCatConst | return none
  let V := (← get).vocab
  pure ((V.needs cH).findSome? fun c => match c.conApp with
    | some (k, [.par 1, .par 2, .par 0]) => some k
    | _ => none)

/-- The classes that the product of the types `ta` and `tb` has as their product category, each
at `par 0` (what the class of a product category asks of the type, and that class), and the
constant of the statement: none where the vocabulary has no product categories or one of the
two types is no category. -/
def prodCatClasses (ta tb : Ty) : M (Option (List Ty × Nat)) := do
  let (.tvar ka, .tvar kb) := (ta, tb) | return none
  let some cH ← prodCatConst | return none
  let some pc ← prodCatClass | return none
  let V := (← get).vocab
  let some tcon := V.tycon? pc | return none
  let ha ← classesOf ka
  let hb ← classesOf kb
  unless tcon.argNeeds.all (fun c => V.givesClass ha (Ty.tapp (.tcon c) ta) && V.givesClass hb (Ty.tapp (.tcon c) tb)) do
    return none
  let own : List Ty := tcon.needs.map fun c => Ty.tapp (.tcon c) (.par 0)
  pure (some (own ++ [.tapp (.tapp (.tapp (.tcon pc) ta) tb) (.par 0)], cH))

/-- The two categories of which the type `k` of the article is the product category. -/
def prodCatOf (k : Nat) : M (Option (Ty × Ty)) := do
  let some pc ← prodCatClass | return none
  pure ((← classesOf k).findSome? fun cl => match cl.conApp with
    | some (c, [a, b, .tvar k']) => if c == pc && k' == k then some (a, b) else none
    | _ => none)

/-- The product category of `a` and `b` that the scope has bound (`productIn`), if any. -/
def prodCatIn (sc : Scope) (a b : Ty) : M (Option Nat) := do
  let some k ← productIn sc a b | return none
  if (← prodCatOf k) == some (a, b) then return some k else return none

/-- The entries of the vocabulary about the product category `p` of `a` and `b` (`Doc.newProduct`):
those whose constants need the class of a product category (`ensureClassEntries`). -/
def ensureProdCatEntries (p a b : Ty) : M Unit := do
  let some pc ← prodCatClass | return
  ensureClassEntries pc p a b

/-- The constant that says of a type that it is the slice category of a category over an object
(the role `over`, `$C/X$`), or under it (`under`, `$X/C$`), with the class that it needs at
`[par 1, par 0]` (`Leanify.Types.OYOverOf C O`). -/
def sliceRole (under : Bool) : M (Option (Nat × Nat)) := do
  let V := (← get).vocab
  let some cH := V.role? (if under then w!"under" else w!"over") | return none
  pure (((V.needs cH).findSome? fun c => match c.conApp with
    | some (k, [.par 1, .par 0]) => some k
    | _ => none).map (cH, ·))

/-- The name of the type that `$C/X$` binds (`Doc.newSlice`), of the letters of the category and
of the object: no letter of an article, since a command of LaTeX has no `@`. -/
def sliceName (under : Bool) (c x : Codes) : Codes :=
  (if under then w!"\\@W" ++ x ++ [47] ++ c else w!"\\@V" ++ c ++ [47] ++ x)

/-- The category whose slice (or coslice) category the type number `k` is, if it is one. -/
def sliceOf (k : Nat) : M (Option Ty) := do
  let mut out : Option Ty := none
  for under in [false, true] do
    if let some (_, oc) ← sliceRole under then
      if let some a := (← classesOf k).findSome? (fun cl => match cl.conApp with
          | some (c, [a, .tvar k']) => if c == oc && k' == k then some a else none
          | _ => none) then out := some a
  pure out

/-- The type of the scope that `$C/X$` (`under`: `$X/C$`) has bound (`Doc.newSlice`), for the
category `c` with the letter `cn` and its object with the letter `xn`: the innermost binder of that
name, bound after the binder of the object, so that a later binder of the letter is another
object. -/
def sliceIn (sc : Scope) (under : Bool) (c : Ty) (cn xn : Codes) : M (Option Nat) := do
  let some (_, oc) ← sliceRole under | return none
  -- (in the scope, or among the binders of the result: the binder is made where a formula of the
  -- result first writes `$C/X$`, after the binders of `C` and `X`)
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  let some (_, .kind k) := (lookupLocal sc (sliceName under cn xn)) <|> (lookupLocal env (sliceName under cn xn)) | return none
  if (← classesOf k).any (fun cl => cl.conApp == some (oc, [c, .tvar k])) then return some k
  return none

/-- The entries written for three types (two slice categories of one category, `[O, O', C]`) or for
four (of two categories, `[O, O', C, D]`), read at the slice category `n` that a formula has bound and
each slice category bound before it, in both orders, once (`Doc.newSlice`): the functors between two
slice categories (`Over.map`, `Over.post`), also from a slice category to itself. Nothing in an
article without slice categories. -/
def ensureSliceTuples (n : Nat) : M Unit := do
  let some c ← sliceOf n | return
  for m in List.range (← get).tyVars.length do
    let some c' ← sliceOf m | continue
    let st ← get
    let mark : Ty := .fn (.fn (.tvar m) (.tvar n)) .prop
    if st.tyMaps.any fun e => e.2.1 == mark then continue
    let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
    let tss : List (List Ty) := if m == n then [[.tvar n, .tvar n, c], [.tvar n, .tvar n, c, c]]
      else if c' == c then [[.tvar m, .tvar n, c], [.tvar n, .tvar m, c], [.tvar m, .tvar n, c, c],
        [.tvar n, .tvar m, c, c]]
      else [[.tvar m, .tvar n, c', c], [.tvar n, .tvar m, c, c']]
    let V := st.vocab
    let V := V.withAdded (tss.map fun ts => V.addedFor V.generic ts (ts.flatMap (V.classesAt classes)))
    set { st with tyMaps := st.tyMaps ++ [(st.tyVars.length, mark, Ty.prop)], vocab := V }
    ensureMaps (.fn (.tvar m) (.tvar n))
    ensureMaps (.fn (.tvar n) (.tvar m))

/-- `$C/X$` (and `$X/C$`) of a category `C` of the scope and an object `X` of it, where the scope has
bound its slice (coslice) category (`Doc.newSlice`): all of that category, as a domain (`$A\in
C/X$`, `$F\colon C/X\to C$`) or an argument of an entry. `none` for any other formula. -/
def sliceTerm (sc : Scope) (a b : MT) : M (Option (Tm × Ty)) := do
  let (.id an, .id bn) := (a, b) | return none
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  match lookupLocal sc an <|> lookupLocal env an, lookupLocal sc bn <|> lookupLocal env bn with
  | some (_, .kind k), some (_, .tvar k') =>
    if k != k' then return none
    let some o ← sliceIn sc false (.tvar k) an bn | return none
    return some (.lam (.tvar o) .tt .tt, .fn (.tvar o) .prop)
  | some (_, .tvar k'), some (_, .kind k) =>
    if k != k' then return none
    let some o ← sliceIn sc true (.tvar k) bn an | return none
    return some (.lam (.tvar o) .tt .tt, .fn (.tvar o) .prop)
  | _, _ => return none

/-- The constant of the role `built:N` of the vocabulary (`$\mathrm{N}(C)$`, `$\mathrm{N}(X)$`: a type
that the reading builds from a category or from an object of a category, such as the arrow category
`$\mathrm{Arr}(C)$` or the subobjects `$\mathrm{Sub}(X)$`), with the class that it needs at
`[par 1, par 0]` (`Leanify.Types.OXArrowOf C A`), and whether its argument is an object (the
statement of the role then takes it, `C ⟶ prop`) rather than the category itself. -/
def builtRole (nm : Codes) : M (Option (Nat × Nat × Bool)) := do
  let V := (← get).vocab
  let some cH := V.role? (w!"built:" ++ nm) | return none
  let some oc := (V.needs cH).findSome? (fun c => match c.conApp with
    | some (k, [.par 1, .par 0]) => some k
    | _ => none) | return none
  let obj : Bool := match (V.const? cH).getD .prop with
    | .prop => false
    | _ => true
  pure (some (cH, oc, obj))

/-- The names `N` of the roles `built:N` of the vocabulary. -/
def builtNames : M (List Codes) := do
  let pre := w!"built:"
  pure ((← get).vocab.roles.filterMap fun (r, _) => if pre.isPrefixOf r then some (r.drop pre.length) else none)

/-- The name of the type that `$\mathrm{N}(a)$` binds (`Doc.newBuilt`): no letter of an article, since
a command of LaTeX has no `@`. -/
def builtName (nm a : Codes) : Codes := w!"\\@B" ++ nm ++ [40] ++ a ++ [41]

/-- The category from which the type number `k` is built (`$\mathrm{N}(C)$`, or the category of the
object of `$\mathrm{N}(X)$`), if it is one. -/
def builtOf (k : Nat) : M (Option Ty) := do
  let mut out : Option Ty := none
  for nm in ← builtNames do
    if let some (_, oc, _) ← builtRole nm then
      if let some a := (← classesOf k).findSome? (fun cl => match cl.conApp with
          | some (c, [a, .tvar k']) => if c == oc && k' == k then some a else none
          | _ => none) then out := some a
  pure out

/-- The type of the scope that `$\mathrm{N}(a)$` has bound (`Doc.newBuilt`), for the category `c` (of
the letter `a`, or of the object with the letter `a`): the innermost binder of that name, bound after
the binder of `a`, so that a later binder of the letter is another category or object. -/
def builtIn (sc : Scope) (nm : Codes) (c : Ty) (a : Codes) : M (Option Nat) := do
  let some (_, oc, _) ← builtRole nm | return none
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  let some (_, .kind k) := (lookupLocal sc (builtName nm a)) <|> (lookupLocal env (builtName nm a)) | return none
  if (← classesOf k).any (fun cl => cl.conApp == some (oc, [c, .tvar k])) then return some k
  return none

/-- The entries written for three types (two built types of one category, `[B, B', C]`) or for four
(of two categories, `[B, B', C, D]`), read at the built type `n` and each built type bound before it,
in both orders, once (`Doc.newBuilt`): the functors between two arrow categories
(`Functor.mapArrow`), between the subobjects of two objects (`Subobject.pullback`). Nothing in an
article without built types. -/
def ensureBuiltTuples (n : Nat) : M Unit := do
  let some c ← builtOf n | return
  for m in List.range (← get).tyVars.length do
    let some c' ← builtOf m | continue
    let st ← get
    let mark : Ty := .fn (.fn (.tvar n) (.tvar m)) .prop
    if st.tyMaps.any fun e => e.2.1 == mark then continue
    let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
    let tss : List (List Ty) := if m == n then [[.tvar n, .tvar n, c], [.tvar n, .tvar n, c, c]]
      else if c' == c then [[.tvar m, .tvar n, c], [.tvar n, .tvar m, c], [.tvar m, .tvar n, c, c],
        [.tvar n, .tvar m, c, c]]
      else [[.tvar m, .tvar n, c', c], [.tvar n, .tvar m, c, c']]
    let V := st.vocab
    let V := V.withAdded (tss.map fun ts => V.addedFor V.generic ts (ts.flatMap (V.classesAt classes)))
    set { st with tyMaps := st.tyMaps ++ [(st.tyVars.length, mark, Ty.prop)], vocab := V }
    ensureMaps (.fn (.tvar m) (.tvar n))
    ensureMaps (.fn (.tvar n) (.tvar m))

/-- `$\mathrm{N}(a)$` of a letter `a` that the scope binds as a category (or as an object of one, where
the role takes an object), where the scope has bound the type that it builds (`Doc.newBuilt`): all of
that type, as a domain (`$A\in\mathrm{Arr}(C)$`) or an argument of an entry. `none` for any other
formula, and where the article gives `N` a meaning of its own. -/
def builtTerm (sc : Scope) (m : MT) : M (Option (Tm × Ty)) := do
  let .app (.id nm) [.id a] := m | return none
  if (lookupLocal sc nm).isSome then return none
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  -- (the argument: a letter of a category or of an object, before the vocabulary is searched)
  let some (_, ta) := lookupLocal sc a <|> lookupLocal env a | return none
  match ta with
  | .kind _ | .tvar _ => pure ()
  | _ => return none
  let some (_, _, obj) ← builtRole nm | return none
  if (← lookupGlob nm).isSome then return none
  let some c := (match ta with
    | .kind k => if obj then none else some (Ty.tvar k)
    | .tvar k => if obj then some (Ty.tvar k) else none
    | _ => none) | return none
  let some o ← builtIn sc nm c a | return none
  return some (.lam (.tvar o) .tt .tt, .fn (.tvar o) .prop)

/-- A variable of the scope that is an element of the domain of a set of sets (`$B\in
\mathcal{A}$` after `$f\colon\mathcal{A}\to X$`), as the set that it is: the term and the type
of the elements of that set. -/
def domainSet (sc : Scope) (n : Codes) : M (Option (Tm × Ty)) := do
  let some (i, .tvar k) := lookupLocal sc n | return none
  let some (ci, .fn a .prop) ← domainOf k | return none
  return some (.app (.constAt ci [.tvar k, .fn a .prop]) (.loc i), a)

/-- The properties that the binder in force of a type states of it. -/
def propsOf (n : Nat) : M (List Ty) := do
  pure (((← get).tyProps.lookup n).getD [])

/-- The interval type of the vocabulary that `t` is, if it is one (`[0,1]` of the field
`unitsquare`): its elements are numbers. -/
def intervalOf (t : Ty) : M (Option IntervalType) := do
  pure ((← get).vocab.intervals.find? (·.ty == t))

/-- The interval type that the domain `[lo,hi]` is in the article's vocabulary, if any. -/
def intervalType (d : MT) : M (Option IntervalType) := do
  match d with
  | .interval (.num lo) (.num hi) => pure ((← get).vocab.intervals.find? fun i => i.lo == lo && i.hi == hi)
  | _ => pure none

/-- A type of the vocabulary with notation of its own (`\mathbb{C}`): a base type that is
not an interval of real numbers. -/
def ownTy (t : Ty) : M Bool := do
  -- (a type that a constructor of the vocabulary builds from a type of the article, with
  -- notation of its own: the polynomials over a ring, `f+g`, `f(a)`)
  if let .tapp _ _ := t then
    if t.conApp.isSome then return (← get).vocab.methods.any (·.ty == t)
  pure (isBase t && !(← get).vocab.intervals.any (·.ty == t))

/-- The type of a number: the real numbers, or an interval type of the vocabulary. -/
def numTy (t : Ty) : M Bool := do
  pure (t == .real || (← get).vocab.intervals.any (·.ty == t))

/-- Whether `$k_i$` names a family that the article defines, also beside a letter `k` of the scope: this letter has no terms (`hasTerms`), as the function `f` in
`$f_t(x)\coloneqq f(tx)$` and the number `c` in `$c_b\coloneqq c+b$`. -/
def besideFamily (k : Codes) : M Bool := do
  if hasTerms (← get) k then pure false else pure ((← lookupFam k).any (·.2.family))

/-- The result type of a function type applied to `n` arguments. -/
def resultTy : Nat → Ty → Ty
  | 0, t => t
  | n + 1, .fn _ b => resultTy n b
  | _, t => t

/-- A formula with `\vee` or `\wedge` between terms, which the formula parser reads between
statements (`a\vee b=c` as `a ∨ (b = c)`), read with the two as operations that bind closer
than a relation: `(a ⊔ b) = c`, `c ≤ a ⊓ b`. The operations are `\sqcup` and `\sqcap`,
which have a meaning on the elements of a lattice. -/
def latticeMT : Nat → MT → Option MT
  | 0, _ => none
  | f + 1, m =>
    let side (m : MT) : Option (MT × List (Rel × MT)) :=
      match (match m with | .app (.id h) [x] => if Math.besideMarks.contains h then x else m | _ => m) with
      | .lor _ _ | .land _ _ => (latticeMT f m).map fun r => match r with
        | .chain h rs => (h, rs)
        | t => (t, [])
      | .chain h rs => some (h, rs)
      | t => some (t, [])
    let mk (h : MT) (rs : List (Rel × MT)) : MT := if rs.isEmpty then h else .chain h rs
    let both (op : Codes) (a b : MT) : Option MT := do
      let (h, rs) ← side a
      let (h', rs') ← side b
      let join (x y : MT) : MT := .app (.id op) [x, y]
      match rs.reverse with
      | [] => some (mk (join h h') rs')
      | (r, last) :: before => some (mk h (before.reverse ++ [(r, join last h')] ++ rs'))
    match m with
    | .lor a b => both w!"\\sqcup" a b
    | .land a b => both w!"\\sqcap" a b
    | _ => none

def sumBesideText : Codes :=
  w!"$x\\wedge y$ or $x\\vee y$ beside a sum does not say which is applied first: write parentheses, $(x\\wedge y)+z$ or $x\\wedge(y+z)$"

def largeBesideText : Codes :=
  w!"an operator such as $\\sum$, $\\lim$ or $\\sup$ stands before $x\\wedge y$ or $x\\vee y$, and the formula does not say where its argument ends: write parentheses, $\\sum_k(x_k\\wedge y)$ or $(\\sum_kx_k)\\wedge y$"

/-- The finding about a sum without parentheses, or an operator such as `\sum`, beside `\wedge` or `\vee` in the formula (`Math.besideSums`). -/
def sumBeside : Nat → MT → Option Codes
  | 0, _ => none
  | f + 1, m => match m with
    | .land a b | .lor a b => (sumBeside f a).orElse fun _ => sumBeside f b
    | .app (.id h) [_] => if h == w!"@besidesum" then some sumBesideText else if h == w!"@besidelarge" then some largeBesideText else none
    | _ => none

/-- Whether each part of a formula with `\wedge` or `\vee` is a relation of its own: `$x^2=0\lor1+1=0$`. -/
def joinsRelations : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .land a b | .lor a b => joinsRelations f a && joinsRelations f b
    | .app (.id h) [x] => Math.besideMarks.contains h && joinsRelations f x
    | .chain _ rs => !rs.isEmpty
    | _ => false

/-- The formula `m`, `a\wedge b` or `a\vee b`, that is no statement for the reason `e`: read with the two as operations (`latticeMT`). Not two relations, which are
statements by their form: `with $x^2=0$ or $1+1=0$` about an element of a ring is not `$x^2=(0\vee(1+1))=0$`. -/
def latticeTerm (T : MT → M (Tm × Ty)) (m : MT) (st0 : St) (e : Err) : M (Tm × Ty) := do
  if (e.code == E.final && (e.detail == sumBesideText || e.detail == largeBesideText)) || joinsRelations 16 m then throw e
  set st0
  let some m' := latticeMT 16 m | throw e
  let r ← tryCatch (T m') fun _ => do set st0; throw e
  if let some text := sumBeside 16 m then fail E.final text
  pure r

/-- A set of objects that are built from the types of the article (a set of relations on a
type, of maps between two types, of subsets) is a set as a set of elements of a type is: it
has its number of elements, is finite, has subsets and sums over it. The entries of the
vocabulary that are written for every type are read at the type of these objects, once, with
no structure (a type of maps has none from the article). Also a set of objects of a type that the
vocabulary builds from one of the article (a set of unordered pairs of elements of `V`, the edges
of a graph on `V`): `genericAt` holds the type of the set as the mark, since `ensureBuiltSort` marks
the type itself. -/
def ensureSetOf (t : Ty) : M Unit := do
  let .fn β .prop := t | pure ()
  let some mark := (match β with
    | .fn _ _ => some β
    | .tapp _ _ => some t
    | _ => none : Option Ty) | pure ()
  if !β.bound then return
  let st ← get
  if st.genericAt.contains mark || st.genericAt.contains β then return
  set { st with genericAt := st.genericAt ++ [mark], vocab := st.vocab.instancesAt β [] }

/-- The method `op` of the type `t`: its constant, and the constant's type. -/
def method (t : Ty) (op : OpKey) : M (Option (Tm × Ty)) := do
  ensureSetOf t
  let V := (← get).vocab
  pure ((V.methods.find? fun m => m.ty == t && m.op == op).map fun m =>
    -- (a constant written for every type, at the types of the method)
    match V.methodTys.find? fun e => e.1 == t && e.2.1 == op with
    | some (_, _, tys) => (Tm.constAt m.const tys, ((V.const? m.const).getD .prop).instPars tys)
    | none => (Tm.const m.const, (V.const? m.const).getD .prop))

/-- The methods `op` of the type `t`, each with its constant and the constant's type: several
where a type has one notation for arguments of several types (`F(X)` and `F(f)` of a functor,
on objects and on morphisms), or for several types of a second argument (the composition `G\circ
F` of functors with `F` of different sources). -/
def methodsOf (t : Ty) (op : OpKey) : M (List (Tm × Ty)) := do
  ensureSetOf t
  let V := (← get).vocab
  pure ((V.methods.filter fun m => m.ty == t && m.op == op && m.dom.isNone).map fun m =>
    match V.methodTys.find? fun e => e.1 == t && e.2.1 == op with
    | some (_, _, tys) => (Tm.constAt m.const tys, ((V.const? m.const).getD .prop).instPars tys)
    | none => (Tm.const m.const, (V.const? m.const).getD .prop))

/-- The name of a type of the vocabulary, for findings. -/
def tyName (t : Ty) : M Codes := do
  match t with
  | .base k => pure ((((← get).vocab.types[k]?).map (w!"$" ++ · ++ w!"$")).getD w!"this type")
  | .tvar n =>
    match ((← get).tyVars[n]?).map (·.1) with
    -- (the type that a subset is as the domain of a map, `Notation.domainName`)
    | some (92 :: 64 :: 83 :: a) => pure (w!"the subset $" ++ a ++ w!"$ as a domain")
    -- (the product of two types, `Compile.newProduct`: its name has the two)
    | some (92 :: 64 :: 80 :: a) => pure (w!"$" ++ a ++ w!"$")
    -- (the tensor product of two modules, `Doc.newTensor`: its name has the three)
    | some (92 :: 64 :: 84 :: a) => pure (w!"$" ++ a ++ w!"$")
    -- (a category of functors, `Doc.newFunctorCat`: its name is its formula)
    | some (92 :: 64 :: 70 :: a) => pure (w!"$" ++ a ++ w!"$")
    | some nm => pure (w!"$" ++ nm ++ w!"$")
    | none => pure w!"this type"
  | _ => pure w!"this type"

/-- Whether a type is a product that the reading has bound (`Compile.newProduct`). -/
def isProductType (t : Ty) : M Bool := do
  match t with
  | .tvar n => pure ((((← get).tyVars[n]?).map fun (e : Codes × List Ty) => (w!"\\@P").isPrefixOf e.1).getD false)
  | _ => pure false

/-- What a finding says of a structure that is asked for on a product. -/
def productPlain : Codes :=
  w!"the product of two types has from them the structures that are those of a product whatever the article means (the operations of two groups or of two rings, in each component, and the product topology), and no other: a distance on a product is one that the article names"

/-- What kind of object a type is, for findings (`a set of numbers`, `a number`). -/
def kindName (t : Ty) : M Codes := do
  match t with
  | .real => pure w!"a number"
  | .prop => pure w!"a statement"
  | .base k => pure ((((← get).vocab.types[k]?).map (w!"an object of the type $" ++ · ++ w!"$")).getD w!"an object of a type of the vocabulary")
  | .fn .real .prop => pure w!"a set of numbers"
  | .fn _ .prop => pure w!"a set"
  | .fn _ (.fn _ .prop) => pure w!"a set of pairs"
  | .fn .real .real => pure w!"a real function"
  | .fn _ _ => pure w!"a function"
  | .tvar n =>
    match ((← get).tyVars[n]?).map (·.1) with
    | some (92 :: 64 :: 83 :: a) => pure (w!"an element of the subset $" ++ a ++ w!"$ as a domain")
    | some (92 :: 64 :: 80 :: a) => pure (w!"an element of $" ++ a ++ w!"$")
    | some (92 :: 64 :: 84 :: a) => pure (w!"an element of $" ++ a ++ w!"$")
    | some (92 :: 64 :: 70 :: a) => pure (w!"an object of $" ++ a ++ w!"$")
    | some nm => pure (w!"an element of $" ++ nm ++ w!"$")
    | none => pure w!"an element of a type of the article"
  | .kind _ => pure w!"a type of the article"
  | .par _ => pure w!"an object of any type"
  | .tcon _ | .tapp _ _ => pure w!"a structure"

/-- The finding for an object of the kind `src` where one of the kind `dst` is expected. -/
def kindMismatch {α : Type} (src dst : Ty) : M α := do
  fail E.type ((← kindName src) ++ w!" where " ++ (← kindName dst) ++ w!" is expected")

/-- The notation `op`, for findings. -/
def opName : OpKey → Codes
  | .ofReal => w!"a real number" | .add => w!"$+$" | .sub | .neg => w!"$-$"
  | .mul => w!"$\\cdot$" | .div => w!"$/$" | .pow => w!"a power"
  | .abs => w!"$\\lvert\\cdot\\rvert$" | .sum => w!"$\\sum$" | .prod => w!"$\\prod$"
  | .le | .lt => w!"an order ($\\le$, $<$)" | .fn n => w!"$" ++ n ++ w!"$"
  | .decor n => w!"$" ++ n ++ w!"$" | .call => w!"an application to a number"
  | .eq => w!"$=$" | .ofRealIn => w!"a number in a set" | .inv => w!"an inverse" | .sig => w!"a signature"

/-- The arguments of an operation on the type `t`, where each is an element of one domain of
a set of objects of `t` (the inclusion of the domain at an element, `Elab.domainOf`): the
number of the domain, its inclusion, and the elements. -/
def domainArgs (t : Ty) (args : List Tm) : M (Option (Nat × Tm × List Tm)) := do
  let V := (← get).vocab
  let some ci := V.role? w!"inclusion" | return none
  match args with
  | .app (.constAt i [.tvar k, t']) _ :: _ =>
    if i != ci || t' != t then return none
    let ι : Tm := .constAt ci [.tvar k, t]
    let inner := args.filterMap fun a => match a with
      | .app f s => if f == ι then some s else none
      | _ => none
    if inner.length == args.length then return some (k, ι, inner) else return none
  | _ => return none

/-- The method `@smul` of the type `t` with scalars of the type `s`, of several (a module over
an algebra and over its ring: the multiples by each): its constant and the constant's type. -/
def smulBy (t s : Ty) : M (Option (Tm × Ty)) := do
  ensureSetOf t
  let V := (← get).vocab
  let cands := (V.methodTys.filter fun e => e.1 == t && e.2.1 == .fn w!"@smul").filterMap fun (_, _, tys) =>
    (V.methods.find? fun m => m.ty == t && m.op == .fn w!"@smul" &&
      match ((V.const? m.const).getD .prop).instPars tys with
      | .fn a _ => a == s
      | _ => false).map fun m => (Tm.constAt m.const tys, ((V.const? m.const).getD .prop).instPars tys)
  pure cands.head?

/-- `op` on elements of `t`, applied to `args`: the method's constant. -/
def callMethodAt (t : Ty) (op : OpKey) (args : List Tm) : M (Tm × Ty) := do
  match op with
  | .fn n => usualMeaning n
  | .abs => usualMeaning w!"|v|"
  | _ => pure ()
  let some (c, cty) ← method t op
    | do
      -- (the second reading of a sentence, `St.asElements`, only asks whether its letters can be elements: of a semigroup, whose powers the vocabulary does not
      -- have, or of a ring without a product, a Lie ring)
      if (← get).asElements.isSome then
        let has (op : OpKey) : M Bool := do pure (← method t op).isSome
        if (op == .pow && (← has .mul)) || (op == .mul && (← has .add) && !(← has (.fn w!"@smul"))) then
          if let x :: _ := args then return (x, t)
      fail E.finding (opName op ++ w!" has no meaning on " ++ (← tyName t) ++ w!" in the vocabulary")
  -- (a notation defined on some elements only, such as the product of two matrices of
  -- matching sizes: the claim asks that its arguments are such elements)
  let dom := ((← get).vocab.methods.find? fun m => m.ty == t && m.op == op).bind (·.dom)
  match dom with
  | some d => pure (.guard (args.foldl .app d) (args.foldl .app c), resultTy args.length cty)
  | none => pure (args.foldl .app c, resultTy args.length cty)

/-- The notation `op` of the type `t` at the arguments. Of elements of one domain of a set of
objects of `t` that has the notation itself, with a value in `t`, it is the notation of the
domain, and its value the object that this element is: a domain has a structure only from
`t` (`inducedOnDomain`), so the two are the same object (the product of two elements of a
subgroup), and the value is known to be an element of the domain. -/
def callMethod (t : Ty) (op : OpKey) (args : List Tm) : M (Tm × Ty) := do
  if let some (k, ι, inner) ← domainArgs t args then
    if (← method (.tvar k) op).isSome then
      let st0 ← get
      let (r, rty) ← callMethodAt (.tvar k) op inner
      if rty == .tvar k then return (.app ι r, t)
      set st0
  callMethodAt t op args

/-- The interval of a type that the article binds with an order, by its ends (`none`: no end
on that side): `[a,b]`, `(a,b]`, `[a,b)`, `(a,b)`, `[a,\infty)`, `(a,\infty)`,
`(-\infty,b]`, `(-\infty,b)`, a set of elements of the type. `none`: the type has no order
in the vocabulary. -/
def orderInterval (t : Ty) (lo hi : Option Tm) (lopen ropen : Bool) : M (Option (Tm × Ty)) := do
  let key : Option Codes := match lo, hi with
    | some _, some _ => some (if lopen then (if ropen then w!"@Ioo" else w!"@Ioc") else (if ropen then w!"@Ico" else w!"@Icc"))
    | some _, none => some (if lopen then w!"@Ioi" else w!"@Ici")
    | none, some _ => some (if ropen then w!"@Iio" else w!"@Iic")
    | none, none => none
  let some key := key | return none
  if (← method t (.fn key)).isNone then return none
  some <$> callMethod t (.fn key) (lo.toList ++ hi.toList)

/-- `z^n` for a numeral `n`, of an element of a type with powers: of a type that the article
binds, Lean's power with that natural number (`g ^ 2`); else the method of the type. -/
def powLit (t : Ty) (z : Tm) (n : Nat) : M (Tm × Ty) := do
  match t with
  | .tvar _ =>
    if (← method t .pow).isSome then
      -- (of an element of a domain with powers of its own: the power in the domain)
      if let some (k, ι, [s]) ← domainArgs t [z] then
        if (← method (.tvar k) .pow).isSome then return (.app ι (.powNat s n), t)
      pure (.powNat z n, t)
    else callMethod t .pow [z, .num n]
  | _ => callMethod t .pow [z, .num n]

/-- The numerals of a set of numerals given by its elements (`\{0,1\}`: `x = 0 ∨ x = 1`). -/
def numeralSet : Tm → Option (List Nat)
  | .eq (.loc 0) (.num n) => some [n]
  | .or a b => match numeralSet a, numeralSet b with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none
  | _ => none

/-- The letters as formulas, for a message: `$x$, $y$ and $z$`. -/
def namedLetters (vs : List Codes) : Codes :=
  match (vs.map fun v => w!"$" ++ v ++ w!"$").reverse with
  | [] => []
  | [q] => q
  | q :: rest => (rest.reverse.intersperse w!", ").flatten ++ w!" and " ++ q

/-- How the text can introduce the letters `vs` as elements of the type with the name `ty`. -/
def introduceText (vs : List Codes) (ty : Codes) : Codes :=
  let xs := (vs.intersperse w!",").flatten ++ w!"\\in " ++ ty.filter (· != 36)
  w!"(Let $" ++ xs ++ w!"$.; If $" ++ xs ++ w!"$ and …; for all $" ++ xs ++ w!"$" ++
    (if vs.length == 1 then w!"; $\\{" ++ xs ++ w!" : …\\}$" else []) ++ w!")"

/-- A number as an element of the `k`-th type that the article binds: a numeral, where a
class of the type has it. -/
def numeralAt (t : Tm) (k : Nat) : M Tm := do
  let dst : Ty := .tvar k
  let V := (← get).vocab
  let have_ ← classesOf k
  if let .num n := t then
    let lit := if n ≥ 2 then 2 else n
    let ok := V.numeralClasses.any fun (ns, i) => ns.contains lit && V.givesClass have_ (.tapp (.tcon i) dst)
    if ok then return .numAt n dst
  -- (`$x=1$ or $x=-1$` in a field: minus the numeral of the type)
  if let .neg (.num n) := t then
    let lit := if n ≥ 2 then 2 else n
    let ok := V.numeralClasses.any fun (ns, i) => ns.contains lit && V.givesClass have_ (.tapp (.tcon i) dst)
    if ok && (← method dst .neg).isSome then return (← callMethod dst .neg [.numAt n dst]).1
  -- (a formula with letters that nothing introduces, the product of `If $xy\in H$, …`)
  -- (not in a proof, whose sentences before this one may have chosen the letter, `Choose $t\in T$.`)
  let st ← get
  let made := st.lettersMade.eraseDups.reverse
  if !made.isEmpty && st.curProved.isNone && shift 1 0 t != t then
    let name ← tyName dst
    fail E.finding (w!"nothing says what " ++ namedLetters made ++ (if made.length == 1 then w!" is" else w!" are") ++
      w!", and a number is not an element of " ++ name ++ w!": introduce " ++ (if made.length == 1 then w!"it" else w!"them") ++ w!" first " ++
      introduceText made name)
  fail E.finding (w!"this number is not an element of " ++ (← tyName dst) ++ w!": a numeral is an element of a type whose class has it ($1$ in a group; $0$, $1$, $2$, … in a ring)")

/-- Whether `s` is a set of numerals where the other side `o` is a set of elements of a type
that the article binds (`\{1\}` beside a subset of a group). -/
def numeralsFor (s o : Tm × Ty) : Bool :=
  match s.1, s.2, o.2 with
  | .lam .real .tt body, .fn .real .prop, .fn (.tvar _) .prop => (numeralSet body).isSome
  | _, _, _ => false

/-- The notion of the vocabulary with the words `name` and the type `t` (at the types of the article at
which it is read), as a function of its variables. -/
def notionAt (name : Phrase) (t : Ty) : M (Option Tm) := do
  pure (((← get).vocab.notions.find? fun n => n.ty == t && n.name == name).map (·.value))

/-- The two elements of a set display `\{u,v\}` of elements of the type `a`, and `a`. -/
def twoElements (t : Tm) (ty : Ty) : Option (Tm × Tm × Ty) :=
  match t, ty with
  | .lam _ .tt (.or (.eq (.loc 0) u) (.eq (.loc 0) v)), .fn a .prop =>
    let u' := Tm.subst .tt 0 u
    let v' := Tm.subst .tt 0 v
    if shift 1 0 u' == u && shift 1 0 v' == v then some (u', v', a) else none
  | _, _ => none

/-- `\{u,v\}` where an unordered pair of elements is asked, the type `dst` that the vocabulary builds
from the type of `u` and `v` (`\{u,v\}\in E` for the edges of a graph on `V`): the pair, in the words
of the vocabulary, `unordered pair of $u$ and $v$`. -/
def asPair (t : Tm) (src dst : Ty) : M (Option Tm) := do
  let .tapp (.tcon _) b := dst | return none
  let some (u, v, a) := twoElements t src | return none
  if a != b then return none
  pure ((← notionAt [.w w!"unordered", .w w!"pair", .w w!"of", .v, .w w!"and", .v] (.fn a (.fn a dst))).map fun f =>
    .app (.app f u) v)

/-- The image `f(e)=\{f(u),f(v)\}` of an unordered pair `e=\{u,v\}` under a map of its members, in the
words of the vocabulary, `pair image of $e$ under $f$`. -/
def pairImage (f : Tm) (dom cod : Ty) (e : Tm) (t : Ty) : M (Option (Tm × Ty)) := do
  let .tapp (.tcon k) a := t | return none
  if a != dom then return none
  let t' : Ty := .tapp (.tcon k) cod
  ensureMaps (.fn dom cod)
  pure ((← notionAt [.w w!"pair", .w w!"image", .w w!"of", .v, .w w!"under", .v] (.fn t (.fn (.fn dom cod) t'))).map fun g =>
    (.app (.app g e) f, t'))

/-- `f a₁ … aₙ`, β-reduced where `f` is a λ without a domain. -/
def betaAll : Tm → List Tm → Tm
  | .lam _ .tt b, a :: as => betaAll (Tm.subst a 0 b) as
  | f, as => as.foldl .app f

/-- The zero of the size of an object of the type `t`, as a function of the object, in the words of the vocabulary (`zero vector of the dimension of
$x$`), where the objects of the type have a size. A number is no object of such a type by itself: in `$x=0$` it is this zero (`equalsNumber`). -/
def zeroLike (t : Ty) : M (Option Tm) := do
  if !isBase t then return none
  pure (((← get).vocab.notions.find? fun n => n.ty == .fn t t && n.name.head? == some (.w w!"zero")).map (·.value))

/-- The term `t` of the type `src` as one of the type `dst`. `scalar`: a number beside an object with a size, in a product, a sum or an order (`cx`,
`x\ge0`), is an object of the size of a number. -/
def coerce (t : Tm) (src dst : Ty) (scalar : Bool := false) : M Tm := do
  if src == dst then return t
  -- (`\{u,v\}` as an unordered pair)
  if let some p ← asPair t src dst then return p
  -- an object where an element of a domain is asked (`f(a)` for `f\colon A\to Y`): the
  -- element whose inclusion it is. An object that is not written as one (`f(a\cdot b)`)
  -- would need a proof that it lies in the set
  if let .tvar k := dst then
    if let some (i, s) ← domainOf k then
      if src == s then
        match t with
        | .app (.constAt j _) u => if j == i then return u
        | _ => pure ()
        fail E.finding (w!"an element of the domain of a set is asked here, and this term is not one of the letters bound in that set (Let $a\\in A$) or a value of a map into it")
  -- a numeral as an element of a type that the article binds: Lean's numeral of the type,
  -- where a class of the type has it (`1` in a group; `0`, `1`, `2`, … in a ring)
  if let (.real, .tvar k) := (src, dst) then
    return ← numeralAt t k
  -- the empty set as a set of other objects (`A\cap B\neq\emptyset` of subsets of a space)
  if let (.lam .real .tt (.not .tt), .fn .real .prop, .fn d .prop) := (t, src, dst) then
    return .lam d .tt (.not .tt)
  -- a set of numerals as a set of elements of a type that the article binds (`\{1\}` in a
  -- group, `\{0,1\}` in a ring): each numeral as an element of the type
  if let (.lam .real .tt body, .fn .real .prop, .fn (.tvar k) .prop) := (t, src, dst) then
    if let some ns := numeralSet body then
      let els ← ns.mapM fun n => numeralAt (.num n) k
      match els.map fun e => Tm.eq (.loc 0) e with
      | e :: es => return .lam (.tvar k) .tt (es.foldl (fun acc q => .or acc q) e)
      | [] => pure ()
  -- a real function as a function on an interval type of the vocabulary (`e_v` of `x\in\mathbb{R}`
  -- as an element of `L^2` on `[0,1]`): its restriction
  if let (.fn .real .real, .fn d .real) := (src, dst) then
    if let some iv ← intervalOf d then
      return .lam d .tt (.app (shift 1 0 t) (.app (.const iv.val) (.loc 0)))
  -- a real function as a map of an interval type (`\zeta_c:[0,1]\to[0,1]` of a real variable
  -- as a map of `[0,1]`, in `\gamma_{\zeta_c}`): its restriction, with values that have to
  -- lie in the interval
  if let (.fn .real .real, .fn d e) := (src, dst) then
    if d == e then
      if let some iv ← intervalOf d then
        let v := Tm.app (shift 1 0 t) (.app (.const iv.val) (.loc 0))
        let inside := Tm.and (.le (.num iv.lo) v) (.le v (.num iv.hi))
        return .lam d .tt (.guard inside (.app (.const iv.point) v))
  -- a set of real numbers, or of pairs of them, as a set of points of an interval type (or of
  -- pairs of points): the points whose numbers lie in it (`\{(x,T(x)):x\in[0,1]\}` as a
  -- subset of the square)
  if let (.fn .real .prop, .fn d .prop) := (src, dst) then
    if let some iv ← intervalOf d then
      return .lam d .tt (.app (shift 1 0 t) (.app (.const iv.val) (.loc 0)))
  if let (.fn .real (.fn .real .prop), .fn d (.fn e .prop)) := (src, dst) then
    if d == e then
      if let some iv ← intervalOf d then
        return .lam d .tt (.lam d .tt (.app (.app (shift 2 0 t) (.app (.const iv.val) (.loc 1)))
          (.app (.const iv.val) (.loc 0))))
  -- a function of one point as a kernel: a function of the first term of a sequence
  -- (`K_F` for `F(x)=\sqrt3(2x-1)`)
  if let .fn (.fn .real pt) .real := dst then
    if let some iv ← intervalOf pt then
      let first := Tm.app (.loc 0) (.num 1)
      if src == Ty.fn pt .real then return .lam (.fn .real pt) .tt (.app (shift 1 0 t) first)
      if src == Ty.fn .real .real then
        return .lam (.fn .real pt) .tt (.app (shift 1 0 t) (.app (.const iv.val) first))
  -- an element of an interval type is the number it is
  let (t, src) ← match ← intervalOf src with
    | some iv => pure (Tm.app (.const iv.val) t, Ty.real)
    | none => pure (t, src)
  if src == dst then return t
  -- an element of one type of the vocabulary as an element of another, whose method `@of`
  -- takes it (a vector as the constant random vector, in `X+b`)
  if isBase src && isBase dst then
    let V := (← get).vocab
    if let some m := V.methods.find? fun m => m.ty == dst && m.op == .fn w!"@of" && (V.const? m.const).getD .prop == .fn src dst then
      return .app (.const m.const) t
  if src != .real then
    -- (`Let $i<j<k$.`, where nothing says what `i` is)
    if let .const k := t then
      if (← get).vocab.symbols.any fun s => s.sym == w!"\\mathrm{i}" && s.const == some k then
        fail E.type ((← kindName src) ++ w!", the imaginary unit $\\mathrm{i}$, where " ++ (← kindName dst) ++
          w!" is expected. For a letter $i$, say first what it is (Let $i$ be an integer.)")
    kindMismatch src dst
  match ← intervalOf dst with
  -- a number as an element of an interval type: defined for the numbers of the interval
  | some iv =>
    let inside := Tm.lam .real .tt (.and (.le (.num iv.lo) (.loc 0)) (.le (.loc 0) (.num iv.hi)))
    pure (.guard (.app inside t) (.app (.const iv.point) t))
  | none =>
    -- a real number as an element of a type of the vocabulary (its method `ofReal`)
    if isBase dst then
      if !scalar && (← zeroLike dst).isSome then
        fail E.finding (if t == .num 0 then
            w!"a number stands where a vector or a matrix is asked, and nothing says of which size it is: name the object that is meant (Let $o$ be the zero vector in $\\mathbb{R}^n$.)"
          else w!"a number stands where a vector or a matrix is asked, and a number is neither: name the object that is meant (Let $v$ be a vector in $\\mathbb{R}^n$.)")
      match ← method dst .ofReal with
      | some (c, _) =>
        -- (defined where the method's domain holds: a nonnegative number as an element of
        -- `[0,\infty]`)
        match ((← get).vocab.methods.find? fun m => m.ty == dst && m.op == .ofReal).bind (·.dom) with
        | some d => pure (.guard (.app d t) (.app c t))
        | none => pure (.app c t)
      | none => kindMismatch src dst
    else kindMismatch src dst

def asReal (p : Tm × Ty) : M Tm := coerce p.1 p.2 .real

/-- `x=c` for an object `x` of a type `t` whose objects have a size, and a number `c`. `$x=0$` says that `x` is the zero of its size. Another number is an
object of the size of a number, and the equation has a meaning where the difference has one (`$x^\top x=1$` for a column `x`). -/
def equalsNumber (t : Ty) (x y : Tm × Ty) : M (Option Tm) := do
  let some zero ← zeroLike t | return none
  let (obj, num) := if x.2 == t then (x, y) else (y, x)
  if obj.2 != t || num.2 == t then return none
  let st ← get
  let some c ← tryCatch (some <$> asReal num) (fun _ => do set st; pure none) | return none
  if c == .num 0 then return some (.eq obj.1 (betaAll zero [obj.1]))
  let e ← coerce c .real t true
  let same := (st.vocab.methods.find? fun m => m.ty == t && m.op == .sub).bind (·.dom)
  pure (some (match same with | some d => .guard (betaAll d [obj.1, e]) (.eq obj.1 e) | none => .eq obj.1 e))

/-- The zero of the size that the set `p` says of its objects of the type `t`: for the vectors `x` with `\dim(x)=n`, `\mathbb{R}^n`, the zero vector in it. -/
def zeroOfSize (t : Ty) (p : Tm) : M (Option Tm) := do
  if !isBase t then return none
  let V := (← get).vocab
  let named (ty : Ty) (ws : List Codes) : Option Tm := (V.notions.find? fun n => n.ty == ty && n.name.take ws.length == ws.map PItem.w).map (·.value)
  let (some size, some zero) := (named (.fn t .real) [w!"dimension", w!"of"], named (.fn .real t) [w!"zero", w!"vector"]) | return none
  let says := Tm.conjuncts (betaDeep 64 (.app (shift 1 0 p) (.loc 0)))
  pure (says.findSome? fun c => match c with
    | .eq (.app d (.loc 0)) n =>
      if d == size && Tm.subst (.num 0) 0 n == Tm.subst (.num 1) 0 n then some (.app zero (Tm.subst (.num 0) 0 n)) else none
    | _ => none)

/-- The argument `0` of a function of the type `ty` with the domain `d` in its signature: the zero vector for `f\colon\mathbb{R}^n\to\mathbb{R}`, and
the numbers `0,0` for `f\colon\mathbb{R}^2\to\mathbb{R}`, a function of two numbers. `el` elaborates a set. -/
def zeroIn (el : MT → M (Tm × Ty)) (d : MT) (ty : Ty) : M (Option (List (Tm × Ty))) := do
  let rec places : Ty → Nat
    | .fn .real b => places b + 1
    | _ => 0
  match d, ty with
  | .sup (.id r) (.num k), .fn .real _ => pure (if r == w!"\\mathbb{R}" && 2 ≤ k && places ty == k then some (List.replicate k (.num 0, .real)) else none)
  | _, .fn t _ => do
    if (← zeroLike t).isNone then return none
    let st ← get
    let z ← tryCatch (do
        let (D, u) ← el d
        if u == .fn t .prop then zeroOfSize t D else pure none) fun _ => pure none
    set st
    pure (z.map fun z => [(z, t)])
  | _, _ => pure none

/-- The domain in the signature of a function that the text binds: `\mathbb{R}^n` of `f\colon\mathbb{R}^n\to\mathbb{R}`. -/
def sigDomain (st : St) (sc : Scope) (g : Codes) : Option MT :=
  let here (e : Nat) (h : Codes) : Bool := h == g && (e == st.curEnv || st.curProved == some e)
  if (lookupLocal sc g).isNone then none else
  ((st.sigDoms.find? fun (e, h, _, _) => here e h).map (·.2.2.1)).orElse fun _ => (st.argDoms.find? fun (e, h, _) => here e h).map (·.2.2)

/-- The value of a set `\{e(v) : v\in D\}`: a number where it is one, and otherwise an object of its own type (a point
of a set, an edge, a subset). -/
def valueOf (t : Tm × Ty) : M (Tm × Ty) := do
  let st ← get
  tryCatch (do pure (← asReal t, Ty.real)) fun e => do
    set st
    match t.2 with
    | .prop | .kind _ | .real => throw e
    | _ => pure t

/-- `a op b` with an operand of a vocabulary's type: that type's method `op`, a real
operand being an element of the type; `a/b` is defined when `b` is not `0`. -/
def arith (op : OpKey) (a b : Tm × Ty) : M (Tm × Ty) := do
  -- a scalar times an element of a type that the article binds, which has a multiplication
  -- by scalars and no product of its own (`cx` in a normed space, `av` in a vector space over
  -- a field `K` for `a` in `K`): the scalar multiple; a numeral is a scalar
  if op == .mul && a.2 != b.2 then
    if let .tvar _ := b.2 then
      -- (an algebra has a product of its own too: an element of the type of its scalars
      -- before one of its elements is a scalar, `c(ab)` for `c` in `K`)
      if (← method b.2 .mul).isSome then
        if let some (_, .fn s _) ← method b.2 (.fn w!"@smul") then
          if a.2 == s && s != .real then return ← callMethod b.2 (.fn w!"@smul") [a.1, b.1]
      -- (a module over two types of scalars: the multiple by the one that stands before it)
      if let .tvar _ := a.2 then
        if let some (c, _) ← smulBy b.2 a.2 then
          return (Tm.app (.app c a.1) b.1, b.2)
      if (← method b.2 .mul).isNone then
        if let some (_, .fn s _) ← method b.2 (.fn w!"@smul") then
          if a.2 == s || a.2 == .real then
            let c ← if a.2 == s then pure a.1 else coerce a.1 a.2 s
            return ← callMethod b.2 (.fn w!"@smul") [c, b.1]
          -- (an element of another type of the article before it: no scalar of this one)
          if let .tvar _ := a.2 then
            fail E.finding (w!"an element of " ++ (← tyName a.2) ++ w!" stands before an element of " ++ (← tyName b.2) ++
              w!", whose scalars are the elements of " ++ (← tyName s) ++ w!": the product of the two has no meaning in the vocabulary")
  -- a number before an element of a type that the article binds without a product and without
  -- scalars, an additive monoid or group (`n\cdot a`, `na`): the multiple by an integer, or by a
  -- natural number, the type's method `@zsmul` or `@nsmul` (Mathlib `n • a`). Nothing else reads
  -- a number before such an element (it is no element of the type)
  if op == .mul && a.2 == .real then
    if let .tvar _ := b.2 then
      if (← method b.2 .mul).isNone && (← method b.2 (.fn w!"@smul")).isNone then
        for key in [w!"@zsmul", w!"@nsmul"] do
          if (← method b.2 (.fn key)).isSome then
            return ← callMethod b.2 (.fn key) [a.1, b.1]
  let mixed := (← ownTy a.2) && (← ownTy b.2) && a.2 != b.2
  -- an element of one type acting on an element of another (`AX` of a matrix and a random
  -- vector): the method `@act` of the second type for the first
  if mixed && op == .mul then
    let V := (← get).vocab
    if let some m := V.methods.find? fun m => m.ty == b.2 && m.op == .fn w!"@act" && (V.const? m.const).getD .prop == .fn a.2 (.fn b.2 b.2) then
      let r := Tm.app (.app (.const m.const) a.1) b.1
      return (match m.dom with | some d => .guard (.app (.app d a.1) b.1) r | none => r, b.2)
  -- (of two types of the vocabulary, the one that takes the elements of the other)
  let bFirst ← if mixed then tryCatch (do discard <| coerce a.1 a.2 b.2; pure true) (fun _ => pure false) else pure false
  let t := if (← ownTy a.2) && !bFirst then a.2 else b.2
  let x ← coerce a.1 a.2 t true
  let y ← coerce b.1 b.2 t true
  let r ← callMethod t op [x, y]
  -- (a type with an inverse of its own says where division is meant, in the domain of its
  -- division: a group has no `0` to exclude)
  let ownInv := (← method t .inv).isSome
  if op == .div && !ownInv then
    let zero ← coerce (.num 0) .real t true
    return (.guard (.not (.eq y zero)) r.1, r.2)
  return r

/-- `\sum a_n` where its bounds matter. -/
def sumAllMsg : Codes :=
  w!"a sum without bounds, `\\sum a_n`, is read only as a series of an infinite sequence that converges or diverges (`$\\sum a_n$ converges`, `converges absolutely`); elsewhere write its bounds, `\\sum_{n=0}^{\\infty} a_n`"

/-- What `consecutive` leaves open before the noun `ws`, of which `Grammar.consecutiveStep` has no number. -/
def consecutiveText (ws : Codes) : Codes :=
  if [w!"integers", w!"natural numbers", w!"whole numbers"].any (·.isSuffixOf ws) then
    w!"`consecutive` with a further property of the integers can mean the next integer or the next one with this property: write `consecutive odd integers` (or even) where they are $2$ apart, or say what the second one is ($b=a+1$)"
  else
    w!"`consecutive " ++ ws ++ w!"`: the next one is not a fixed number further, as it is for integers, for odd or even integers and for multiples of $3$. Say that none lies between them (Let $p<q$ be primes such that no prime $r$ satisfies $p<r<q$.)"

/-- The finding for `\mathbb{F}_p` and `\mathbb{Z}/p\mathbb{Z}`. -/
def finiteField : Codes :=
  w!"finite fields and residue rings ($\\mathbb{F}_p$, $\\mathbb{Z}/p\\mathbb{Z}$) are not read: write their elements as integers and equations between them as congruences ($a\\equiv b\\pmod p$)"

/-- That a set of points of an interval type, or of its square, is measurable: asked
where a set function (a measure, of type `(T → Prop) → ℝ` or `(T → T → Prop) → ℝ`) is
applied to it. -/
def measGuard (ivs : List IntervalType) (fnTy : Ty) (arg : Tm) : Option Tm :=
  ivs.findSome? fun iv =>
    if fnTy == .fn (.fn iv.ty .prop) .real then some (.app (.const iv.measurable1) arg)
    else if fnTy == .fn (.fn iv.ty (.fn iv.ty .prop)) .real then some (.app (.const iv.measurable2) arg)
    else none

/-- The types of the article that are bound where the sentence is read: those of the
variables of the result and of the running text. -/
def typesInForce : M (List Nat) := do
  let st ← get
  pure ((st.envBinders ++ st.fixed.map (·.2)).filterMap fun b => match b.ty with
    | .kind m => some m
    | _ => none).eraseDups

/-! Formulas that consist of numerals, where the text has bound types: `a field with $1+1=0$`, `Then $1\ne0$.` -/

/-- The mark of a numeral that stands for an element of a type of the article, with the number of the type. -/
def numeralMark : Codes := w!"@numat"

/-- Whether a formula consists of numerals. -/
def onlyNumerals : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .num _ => true
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .sup x y => onlyNumerals f x && onlyNumerals f y
    | .neg x => onlyNumerals f x
    | .app (.id p) [x] => p == w!"@paren" && onlyNumerals f x
    | _ => false

/-- The value of a formula that consists of numerals, without a quotient (`2^2\cdot3`). -/
def wholeValue : Nat → MT → Option Int
  | 0, _ => none
  | f + 1, m => match m with
    | .num n => some (Int.ofNat n)
    | .add x y => do some ((← wholeValue f x) + (← wholeValue f y))
    | .minus x y => do some ((← wholeValue f x) - (← wholeValue f y))
    | .mul x y => do some ((← wholeValue f x) * (← wholeValue f y))
    | .neg x => (wholeValue f x).map (- ·)
    | .sup x (.num e) => if e ≤ 64 then (wholeValue f x).map (· ^ e) else none
    | .app (.id p) [x] => if p == w!"@paren" then wholeValue f x else none
    | _ => none

/-- The terms of a sum or a product between numerals, `1`, `1` and `1` for `\sum_{i=1}^{3}1`. -/
def termsOfNumerals (v : Codes) (lo hi body : MT) : Option (List MT) :=
  match wholeValue 32 lo, wholeValue 32 hi with
  | some (.ofNat a), some (.ofNat z) => if z < a || z > a + 100 then none else
      some ((List.range (z - a + 1)).map fun k => MT.substId v (.num (a + k)) 64 body)
  | _, _ => none

/-- A formula that consists of numerals (`1+1`, `(-1)^2`, `\frac12`, `\sum_{i=1}^{3}1`, `\{0,1\}`), with `mk n` for the numeral `n`; an exponent stays a number. -/
def numeralsAs (mk : Nat → MT) : Nat → MT → Option MT
  | 0, _ => none
  | f + 1, m => match m with
    | .num n => some (mk n)
    | .add x y => do some (.add (← numeralsAs mk f x) (← numeralsAs mk f y))
    | .minus x y => do some (.minus (← numeralsAs mk f x) (← numeralsAs mk f y))
    | .mul x y => do some (.mul (← numeralsAs mk f x) (← numeralsAs mk f y))
    | .div x y => do some (.div (← numeralsAs mk f x) (← numeralsAs mk f y))
    | .frac x y => do some (.frac (← numeralsAs mk f x) (← numeralsAs mk f y))
    | .neg x => (numeralsAs mk f x).map .neg
    | .sup x e => if onlyNumerals f e then (numeralsAs mk f x).map fun x => .sup x e else none
    | .app (.id p) [x] => if p == w!"@paren" then (numeralsAs mk f x).map fun x => .app (.id p) [x] else none
    | .bigop isSum v lo hi b => do
      match ← (← termsOfNumerals v lo hi b).mapM (numeralsAs mk f) with
      | t :: ts => some (ts.foldl (fun x y => if isSum then .add x y else .mul x y) t)
      | [] => none
    | .finset xs => (xs.mapM (numeralsAs mk f)).map .finset
    | _ => none

/-- Whether a formula is a set of numerals, `\{0,1\}`. -/
def isNumeralSet (m : MT) : Bool := match m with
  | .finset (_ :: _) => (numeralsAs .num 32 m).isSome
  | _ => false

/-- The relations between numerals that can be meant in a type of the article: `1+1=0`, `2\in\{0,1\}`, `\{0\}\subseteq\{0,1\}`. -/
def numeralRel (r : Rel) : Bool := [Rel.eq, .ne, .le, .lt, .ge, .gt, .mem, .nmem, .subset, .supset, .psubset, .psupset].contains r

/-- A numeral as an element of the `k`-th type of the article. -/
def numeralAs (k n : Nat) : MT := .app (.id numeralMark) [.num n, .num k]

/-- A formula about numbers that consists of numerals, some of them between the bars of a norm (`\|1\|`, `2\|1+1\|`), with `mk n` for a numeral `n` between
the bars. -/
def normsAs (mk : Nat → MT) : Nat → MT → Option MT
  | 0, _ => none
  | f + 1, m => match m with
    | .num n => some (.num n)
    | .add x y => do some (.add (← normsAs mk f x) (← normsAs mk f y))
    | .minus x y => do some (.minus (← normsAs mk f x) (← normsAs mk f y))
    | .mul x y => do some (.mul (← normsAs mk f x) (← normsAs mk f y))
    | .div x y => do some (.div (← normsAs mk f x) (← normsAs mk f y))
    | .frac x y => do some (.frac (← normsAs mk f x) (← normsAs mk f y))
    | .neg x => (normsAs mk f x).map .neg
    | .sup x e => if onlyNumerals f e then (normsAs mk f x).map fun x => .sup x e else none
    | .app (.id p) [x] =>
      if p == w!"@norm" then (numeralsAs mk f x).map fun x => .app (.id p) [x]
      else if p == w!"@paren" then (normsAs mk f x).map fun x => .app (.id p) [x] else none
    | _ => none

/-- Whether a formula has a quotient. -/
def hasQuotient : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => (match m with | .div _ _ | .frac _ _ => true | _ => false) || (MT.children m).any (hasQuotient f)

/-- The type that the subscript of a numeral names, `K` in `1_K`. -/
def subscriptType (sc : Scope) : Nat → MT → Option Nat
  | 0, _ => none
  | f + 1, m => match m with
    | .sub (.num _) (.id r) => (match lookupLocal sc r with | some (_, .kind k) => some k | _ => none)
    | m => (MT.children m).findSome? (subscriptType sc f)

/-- The names of a formula outside exponents and the subscripts of numerals. -/
def baseNames : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with
    | .id n => [n]
    | .sub (.num _) (.id _) => []
    | .sup x _ => baseNames f x
    | m => (MT.children m).flatMap (baseNames f)

/-- Whether a formula has the bars of a norm. -/
def hasNorm : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => (match m with | .app (.id p) _ => p == w!"@norm" | _ => false) || (MT.children m).any (hasNorm f)

/-- A number times the numeral `1` in a formula (`n\cdot1`, `p1`, `\sum_{i=1}^{n}1`), which nobody writes of numbers. -/
def timesOne : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => (match m with
    | .mul x (.num 1) | .mul (.num 1) x => !onlyNumerals f x
    | .bigop _ _ lo hi b => onlyNumerals f b && !(onlyNumerals f lo && onlyNumerals f hi)
    | _ => false) || (match m with
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => timesOne f x || timesOne f y
    | .neg x | .app (.id _) [x] | .bigop _ _ _ _ x => timesOne f x
    | _ => false)

/-- The index letters of the sums and products of a formula. -/
def indexLetters : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => (match m with | .bigop _ v _ _ _ => [v] | _ => []) ++ (MT.children m).flatMap (indexLetters f)

/-- The types that the scope or the text around it has bound and that no other type gives (as a subset gives its domain). -/
def typesOfText (sc : Scope) : M (List Nat) := do
  let st ← get
  let own (k : Nat) : Bool := match (st.tyVars[k]?).map (·.1) with
    | some (92 :: 64 :: _) => false
    | _ => true
  let bound := sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none
  pure (((bound ++ (← typesInForce)).eraseDups).filter own)

/-- Whether `0`, `1` and a sum are read in the `k`-th type of the article: a ring, a field. -/
def isRingType (k : Nat) : M Bool := do
  let st ← get
  let ok ← tryCatch (do
    discard <| numeralAt (.num 0) k
    discard <| numeralAt (.num 1) k
    pure (← method (.tvar k) .add).isSome) fun _ => pure false
  set st
  pure ok

/-- A relation between formulas that consist of numerals, with `mk n` for a numeral `n`; where there are the bars of a norm, for one between them. -/
def relationAs (mk : Nat → MT) (x : MT) (rest : List (Rel × MT)) : Option MT := do
  let sides := x :: rest.map (·.2)
  match ← sides.mapM (if sides.any (hasNorm 16) then normsAs mk 32 else numeralsAs mk 32) with
  | y :: ys => some (.chain y ((rest.map (·.1)).zip ys))
  | [] => none

/-- The types among `types` in which such a relation has a meaning. -/
def fittingTypes (tm : MT → M (Tm × Ty)) (types : List Nat) (x : MT) (rest : List (Rel × MT)) : M (List Nat) := do
  let st0 ← get
  types.filterM fun k => do
    let some m := relationAs (numeralAs k) x rest | pure false
    let ok ← tryCatch (do discard <| tm m; pure true) fun _ => pure false
    set st0
    pure ok

/-- The sets that the text has bound whose elements may be written as numerals: `K` of `a field $K$` with the field `structures`. -/
def setsWithNumerals (sc : Scope) : M (List Codes) := do
  let st ← get
  let bound : List (Codes × Ty) := sc ++ (st.envBinders ++ st.fixed.map (·.2)).map fun b => (b.name, b.ty)
  let mut out : List Codes := []
  for (n, t) in bound do
    if let .fn e .prop := t then
      if (← method e .ofRealIn).isSome then out := out ++ [n]
  pure out

/-- The finding about a relation between numerals (`1+1=0`, `1\ne0`) or with a number times `1` (`n\cdot1=0`) where the text has such a set: its elements are written in
the same way. An equation that holds for the numbers (`60=2^2\cdot3\cdot5`) holds for these elements too, and stays one about numbers. -/
def setNumerals (sc : Scope) (x : MT) (rest : List (Rel × MT)) : M Unit := do
  if rest.isEmpty || !(rest.all fun (r, _) => numeralRel r) then return
  let sides := x :: rest.map (·.2)
  let alone := (relationAs (numeralAs 0) x rest).isSome
  let equations := rest.all fun (r, _) => r == .eq
  if !alone && !((equations || rest.all fun (r, _) => r == .eq || r == .ne) && sides.any (timesOne 16)) then return
  if equations && (wholeValue 32 x).isSome && rest.all (fun (_, y) => wholeValue 32 y == wholeValue 32 x) then return
  let some n := (← setsWithNumerals sc).head? | return
  let set : Codes := if n.head? == some 64 then w!"the set that the sentence describes" else w!"$" ++ n ++ w!"$"
  if alone then
    fail E.finding (w!"these numerals can be elements of " ++ set ++ w!", and here they would be numbers: give the element a letter (Let $e$ be the identity of " ++
      (if n.head? == some 64 then w!"$K$" else set) ++ w!".); a numeral beside it is an element as well ($e+e=0$)")
  for v in ((sides.flatMap (MT.names 32)).filter fun v => v.head? != some 64 && !sides.any fun m => (indexLetters 16 m).contains v).eraseDups do
    let isNumber ← match lookupLocal sc v with
      | some (_, t) => pure (t == .real)
      | none => pure ((← lookupGlob v).any fun (_, g) => g.ty == .real)
    if !isNumber then return
  fail E.finding (w!"this formula is one about numbers, and it can be meant in " ++ set ++ w!" (a number stands there for a sum of ones): say it with the characteristic (`of characteristic $p$`)")

/-- The finding about `0` and `1` in a lattice. -/
def boundsFinding (k : Nat) : M Codes := do
  pure (w!"$0$ and $1$ can be the least and the greatest element of " ++ (← tyName (.tvar k)) ++ w!", and in this formula they are numbers: write the two elements with letters that a sentence introduces (Let $a$ be the least element of $L$.)")

/-- The numeral `n` as an element of the `k`-th type, `1_K`. -/
def numeralIn (n k : Nat) : M Tm := tryCatch (numeralAt (.num n) k) fun (e : Err) => do
  if n ≤ 1 && (← method (.tvar k) .le).isSome then fail E.finding (← boundsFinding k)
  throw e

/-- A relation between formulas that consist of numerals (`1+1=0`, `1\ne0`, `\|1\|=1`) where the text has bound types: a statement about the elements of the
one type in which it has a meaning, and in a condition behind the noun phrase of a type (`a field with $1+1=0$`, `St.numeralsOf`) about those of that type.
`none`: a statement about numbers. -/
def typedNumerals (tm : MT → M (Tm × Ty)) (sc : Scope) (x : MT) (rest : List (Rel × MT)) : M (Option (Tm × Ty)) := do
  let st0 ← get
  if st0.tyVars.isEmpty || rest.isEmpty then return none
  if !(rest.all fun (r, _) => numeralRel r) then return none
  let sides := x :: rest.map (·.2)
  let bars := sides.any (hasNorm 16)
  let at_ (k : Nat) : Option MT := relationAs (numeralAs k) x rest
  if (at_ 0).isNone then return none
  let types ← match st0.numeralsOf with
    | some k => pure [k]
    | none => typesOfText sc
  match ← fittingTypes tm types x rest with
  | [k] => do
    -- (the letter of the type is one that the formula is about: a claim is read with the variables that it names)
    if !(sc.any fun ((_, t) : Local) => t == .kind k) then
      if let some (n, _) := st0.tyVars[k]? then fail E.undefined n
    let some m := at_ k | return none
    some <$> tm m
  | [] => do
    -- (`a bounded lattice with $0=1$`)
    let members := sides.flatMap fun m => match m with | .finset xs => xs | m => [m]
    let bounds := members.all (fun m => match m with | .num n => n ≤ 1 | _ => false) && members.any fun m => match m with | .num 1 => true | _ => false
    if bounds then
      for k in types do
        if (← method (.tvar k) .le).isSome && !(← isRingType k) then
          fail E.finding (← boundsFinding k)
    -- (`Let $K$ be a field. Then $\frac10=0$.`, `… Then $\|1\|=1$.`: what has no meaning in `K` is meant there all the same)
    if bars || (sides.any (hasQuotient 16) && rest.all fun (r, _) => r == .eq || r == .ne) then
      for k in types do
        if ← isRingType k then
          let r ← tyName (.tvar k)
          if bars then
            fail E.finding (w!"these bars would be the absolute value of a number, and they can be a norm of " ++ r ++ w!", which the text does not have here: say in words what is meant")
          fail E.finding (w!"these numerals can be elements of " ++ r ++ w!", and the quotient has no meaning there: state it without a quotient, or, if it is about numbers, before " ++ r ++ w!" is introduced")
    -- (`Let $K$ be a field. Then $\{0\}\subseteq\{0,1\}$.`)
    if st0.numeralsOf.isNone && sides.any isNumeralSet then
      for k in types do
        if ← isRingType k then
          let r ← tyName (.tvar k)
          fail E.finding (w!"these numerals can be elements of " ++ r ++ w!", and this relation between them is not read there: write it with equations ($2=0$ or $2=1$)")
    match st0.numeralsOf with
    | some k => fail E.finding (w!"this condition on " ++ (← tyName (.tvar k)) ++ w!" consists of numerals that are no elements of " ++ (← tyName (.tvar k)) ++ w!", so it says nothing of it: leave it out, or say what is meant in words")
    | none => return none
  | a :: b :: _ => do
    let na ← tyName (.tvar a)
    let nb ← tyName (.tvar b)
    let r := (((st0.tyVars[a]?).map (·.1)).getD [])
    fail E.finding (w!"these numerals can be elements of " ++ na ++ w!" and of " ++ nb ++ w!": write of which they are elements as a subscript of one of them ($1_{" ++ r ++ w!"}\\ne0$)")

/-- A formula in which the relations between numerals say whose elements these are, `1_K+1_K=0_K` for `1+1=0`, where that is one type of the text now. The text may
introduce another type with such elements behind it. -/
def withSubscripts (tm : MT → M (Tm × Ty)) (sc : Scope) : Nat → MT → M MT
  | 0, m => pure m
  | f + 1, m => do
    match m with
    | .chain x rest =>
      let st0 ← get
      if st0.tyVars.isEmpty || (relationAs (numeralAs 0) x rest).isNone then return m
      match ← fittingTypes tm (← typesOfText sc) x rest with
      | [k] => match st0.tyVars[k]? with
        | some (r, _) => pure ((relationAs (fun n => .sub (.num n) (.id r)) x rest).getD m)
        | none => pure m
      | _ => pure m
    | .land a b => return .land (← withSubscripts tm sc f a) (← withSubscripts tm sc f b)
    | .lor a b => return .lor (← withSubscripts tm sc f a) (← withSubscripts tm sc f b)
    | .limp a b => return .limp (← withSubscripts tm sc f a) (← withSubscripts tm sc f b)
    | .liff a b => return .liff (← withSubscripts tm sc f a) (← withSubscripts tm sc f b)
    | .lnot a => return .lnot (← withSubscripts tm sc f a)
    | m => pure m

/-- An equation about numbers alone that can be meant in a ring: `n\cdot1=0`, with a ring in force, and any one behind the noun phrase of a ring
(`a field with $p=0$`) or with a numeral that says so (`p=0_K`). -/
def numbersInRing (sc : Scope) (x : MT) (rest : List (Rel × MT)) : M Unit := do
  let st0 ← get
  if st0.tyVars.isEmpty || !(rest.all fun (r, _) => r == .eq || r == .ne) then return
  let sides := x :: rest.map (·.2)
  let times := sides.any (timesOne 16)
  let marked := sides.findSome? (subscriptType sc 16)
  if !times && st0.numeralsOf.isNone && marked.isNone then return
  let names := ((sides.flatMap (if marked.isSome then baseNames 32 else MT.names 32)).filter fun n =>
    n.head? != some 64 && !sides.any fun m => (indexLetters 16 m).contains n).eraseDups
  if names.isEmpty then return
  let mut numbers := true
  for n in names do
    let isNumber ← match lookupLocal sc n with
      | some (_, t) => pure (t == .real)
      | none => pure ((← lookupGlob n).any fun (_, g) => g.ty == .real)
    if !isNumber then numbers := false
  if !numbers then return
  let types ← match marked.orElse fun _ => st0.numeralsOf with
    | some k => pure [k]
    | none => typesOfText sc
  for k in types do
    if ← isRingType k then
      let r ← tyName (.tvar k)
      fail E.finding (w!"this formula is one about numbers, and it can be meant in " ++ r ++ w!" (a number stands there for a sum of ones): say it with the characteristic (`of characteristic $p$`, `the characteristic of " ++ r ++
        w!" divides $n$`); a formula about numbers is a sentence of its own, before " ++ r ++ w!" is introduced")

/-- `x\in\{0,1\}` for an element `x` of a type of the article or of a structure: `x=0` or `x=1`, where the numerals are its elements too. `none`: `x` is a
number. -/
def amongNumerals (tm : MT → M (Tm × Ty)) (x dom : MT) : M (Option MT) := do
  if !isNumeralSet dom || (numeralsAs .num 32 x).isSome then return none
  let .finset (e :: es) := dom | return none
  let st0 ← get
  let ty ← tryCatch (do pure (some (← tm x).2)) fun _ => pure none
  set st0
  let element : Bool := match ty with
    | some (.tvar _) => true
    | some (.base k) => ofElements st0.vocab (.base k)
    | _ => false
  if !element then return none
  let is (e : MT) : MT := .chain x [(.eq, e)]
  pure (some (es.foldl (fun acc e => .lor acc (is e)) (is e)))

/-- What a condition in force says of the subset `n` of a ring, as `St.ringParts`: `Suppose that $A$ is an ideal of $R$.`, `If $A$ and $B$ are prime ideals, then …`. -/
def assumedPart (st : St) (n : Codes) : Option Codes :=
  let rec noun : List Chunk → Option Codes
    | .w w :: r =>
      if [w!"subring", w!"subrings", w!"subfield", w!"subfields"].contains w then some w!"subring" else
      if w != w!"ideal" && w != w!"ideals" then (if [w!"of", w!"in", w!"with"].contains w then none else noun r) else
      match r with
      | [] => some w!"ideal"
      | .w _ :: .m ts :: _ =>
        if ((Grammar.readFormula ts).bind symKey).any fun k => st.tyVars.any (·.1 == k) then some w!"ideal" else some w!"ideal of a subset"
      | _ => some w!"ideal of a subset"
    | _ => none
  let rec says : Nat → Clause → Option Codes
    | 0, _ => none
    | f + 1, c => match c with
      | .both cs => cs.findSome? (says f)
      | .firstOf p q => (says f p).orElse fun _ => says f q
      | .isA m np false => if symKey m == some n then noun np else none
      | _ => none
  (st.under ++ st.envHyps.map (·.clause)).findSome? (says 8)

/-- What the text says of a formula for a subset of a ring: `ideal`, by the noun of its letter, by a condition on it or as a sum, a product or an
intersection of ideals, or the noun of another part that the operations keep. -/
def ringPart (st : St) : Nat → MT → Option Codes
  | 0, _ => none
  | f + 1, m =>
    let both (x y : MT) : Option Codes := match ringPart st f x, ringPart st f y with
      | some a, some b => if a == w!"ideal" && b == w!"ideal" then some a else none
      | _, _ => none
    match m with
    | .app (.id p) [x] => if p == w!"@paren" then ringPart st f x else none
    | .add x y | .mul x y => both x y
    | .app (.id p) [x, y] => if p == w!"\\cap" then both x y else none
    | m => (symKey m).bind fun n =>
      let noted := (st.ringParts.find? fun (e, k, _) => k == n && (e == st.curEnv || st.curProved == some e)).map (·.2.2)
      if noted == some w!"ideal" then noted else (assumedPart st n).orElse fun _ => noted

/-- `IJ` of two ideals `a` and `b`, written `x` and `y`: the ideal that the products generate, in the words of the vocabulary. `none`: of two sets, the set of
the products. -/
def idealProduct (x y : MT) (a b : Tm × Ty) : M (Option (Tm × Ty)) := do
  let st ← get
  if st.ringParts.isEmpty && st.under.isEmpty && st.envHyps.isEmpty then return none
  let .fn e .prop := a.2 | return none
  if (← method e .add).isNone then return none
  let sets : Codes := w!"$\\{ab : a\\in I,\\ b\\in J\\}$ is the set of the products of an element of $I$ and one of $J$"
  match ringPart st 16 x, ringPart st 16 y with
  | none, none => return none
  | p, q => do
    if p == some w!"ideal" && q == some w!"ideal" then
      if let some g ← notionAt [.w w!"product", .w w!"of", .w w!"the", .w w!"ideals", .v, .w w!"and", .v] (.fn a.2 (.fn a.2 a.2)) then
        return some (.app (.app g a.1) b.1, a.2)
      fail E.finding (w!"the product $IJ$ of two ideals is the ideal that the products of their elements generate, and the vocabulary has it for a commutative ring only; " ++ sets)
    fail E.finding (w!"the product of an ideal or of a subring and of another set can be the set of the products or what these generate: write which is meant (" ++ sets ++
      w!"; `the ideal generated by …`)")

/-- The noun of a condition `p` on a subset that makes it an ideal of its ring, or another part that the operations keep (`St.ringParts`). -/
def partNoun (V : Vocab) (p : Tm) : Option Codes :=
  let body := match p with | .lam _ _ b => b | b => b
  (Tm.conjuncts body).findSome? fun c => match c with
    | .app (.app (.constAt i _) s) (.loc 0) =>
      let noun := V.constQuot.getD i []
      if (w!"ideal").isSuffixOf noun then some (match s with | .lam _ .tt .tt => w!"ideal" | _ => w!"ideal of a subset") else none
    | .app (.constAt i _) (.loc 0) => if (V.constStruct.getD i []).isEmpty then none else some w!"subring"
    | _ => none

/-- Whether the type `m` of the article has the structures that the definitions about the
type `n` are stated with: the classes that `n` was bound with, each given by those of `m`. -/
def hasClassesOf (m n : Nat) (σ : List (Nat × Ty) := []) : M Bool := do
  let st ← get
  let cls (k : Nat) : List Ty := ((st.tyVars[k]?).map (·.2)).getD []
  -- (a class over another type of the definition, `Module K V`: at the type that is there
  -- for it, `σ`)
  let σ := if σ.isEmpty then [(n, Ty.tvar m)] else σ
  pure ((cls n).all fun c => st.vocab.givesClass (cls m) (c.substTvars σ))

/-- The name of the definition `i` of the article, for findings: its symbol, or the words of
the notion. -/
def globName (i : Nat) : M Codes := do
  let st ← get
  let key := ((st.globs[i]?).map (·.key)).getD []
  if !key.isEmpty then return w!"$" ++ key ++ w!"$"
  let verbs : List (List Codes × Nat) := st.verbs.map fun e => (e.1, e.2.2)
  match (st.notions ++ st.preds ++ st.nouns ++ verbs ++ st.prefixed).find? (·.2 == i) with
  | some (ws, _) => pure ([34] ++ (ws.intersperse [32]).flatten ++ [34])
  | none => pure w!"this notion of the article"

/-- The definition `i` of the article, whose type is `ty`, at the types `σ` in the places of
its own, if they have the structures that it is stated with (else a finding): the term, its
type and the domains of its arguments there. -/
def globAt (i : Nat) (ty : Ty) (doms : List (Option Tm)) (σ : List (Nat × Ty)) :
    M (Tm × Ty × List (Option Tm)) := do
  let σ := σ.filter fun (n, t) => t != .tvar n
  if σ.isEmpty then return (.glob i, ty, doms)
  let st ← get
  for (n, t) in σ do
    if let .tvar m := t then
      if !(← hasClassesOf m n σ) then
        let cls (k : Nat) : List Ty := ((st.tyVars[k]?).map (·.2)).getD []
        let missing := (cls n).filter fun c => !st.vocab.givesClass (cls m) (c.substTvars σ)
        let names := missing.filterMap fun c => c.conApp.bind fun (k, _) => (st.vocab.tycon? k).map fun tc => w!"`" ++ tc.name ++ w!"`"
        fail E.finding ((← globName i) ++ w!" is defined for " ++
          (← tyName (.tvar n)) ++ w!" with the structure " ++ (names.intersperse w!", ").flatten ++ w!", and " ++ (← tyName t) ++
          w!" was bound without it")
  pure (Tm.mkGlobAt i σ, ty.substTvars σ, doms.map (·.map (Tm.atTypes (Tm.defTvars st.values) σ)))

/-- The definition `i` of the article as it is said of arguments of the types `tys`: a
definition about types that the article binds (`central`, of the elements of a group `G`)
is said of the objects of every type with the same structures, and the types of the
arguments say which (`h` in a group `H`: the definition at `H`). A numeral names no type:
it is an element of the one type in force that has the structures (of `H` in a result
about `H`), or else of the type of the definition; of two such types, it is not read. -/
def globAtArgs (i : Nat) (ty : Ty) (doms : List (Option Tm)) (tys : List Ty) :
    M (Tm × Ty × List (Option Tm)) := do
  if !ty.bound || tys.isEmpty then return (.glob i, ty, doms)
  let st ← get
  let ns := (Tm.defTvars st.values).getD i []
  if ns.isEmpty then return (.glob i, ty, doms)
  -- the types of the first arguments, and the types that they are here
  let rec fit : Ty → List Ty → List (Nat × Ty) → Option (List (Nat × Ty))
    | .fn a b, t :: ts, acc => (Ty.matchTvars ns a t acc).bind (fit b ts)
    | _, _, acc => some acc
  let rec doms' : Ty → List Ty → List Ty
    | .fn a b, _ :: ts => a :: doms' b ts
    | _, _ => []
  let some σ := fit ty tys [] | return (.glob i, ty, doms)
  -- the types of the definition that no argument names and the structures of the named ones
  -- do: the field `K` of a vector space `V` over `K` is the field `F` where `V` is a vector
  -- space `W` over `F` (the class of the same kind on the other type, at its types)
  let cls (k : Nat) : List Ty := ((st.tyVars[k]?).map (·.2)).getD []
  let σ : List (Nat × Ty) := σ.foldl (fun acc (e : Nat × Ty) => match e.2 with
    | .tvar m =>
      (cls e.1).foldl (fun acc c => match c.conApp with
        | some (j, args) =>
          if args.length < 2 then acc else
          ((cls m).findSome? fun c' => match c'.conApp with
            | some (j', args') =>
              if j' == j && args'.length == args.length then
                (args.zip args').foldlM (fun a (pq : Ty × Ty) => Ty.matchTvars ns pq.1 pq.2 a) acc
              else none
            | none => none).getD acc
        | none => acc) acc
    | _ => acc) σ
  -- a type of these arguments that no argument names (numerals only)
  let open_ := ((doms' ty tys).flatMap Ty.tvars).eraseDups.filter fun n => ns.contains n && (σ.lookup n).isNone
  let mut σ := σ
  for n in open_ do
    let cands ← (← typesInForce).filterM fun m => hasClassesOf m n
    match cands with
    | [] => pure ()
    | [m] => σ := σ ++ [(n, .tvar m)]
    | m :: m' :: _ =>
      fail E.finding ((← globName i) ++
        w!" is said of a number here, which is an element of " ++ (← tyName (.tvar m)) ++ w!" and of " ++ (← tyName (.tvar m')) ++
        w!": name the element by a letter ($e\\in " ++ (((st.tyVars[m']?).map (·.1)).getD w!"H") ++ w!"$ with $e=1$)")
  globAt i ty doms σ

/-- Apply a head of type `ty` to arguments, inserting coercions, the domain
guards of the head's definition, and measurability guards for measures; with the
domains of the arguments that are left. -/
def applyArgs (head : Tm) (ty : Ty) (doms : List (Option Tm)) :
    List (Tm × Ty) → M (Tm × Ty × List (Option Tm))
  | [] => do
    -- (a value in the domain of a set, `f(y)` for `f\colon Y\to A`: the object that it is)
    if let .tvar k := ty then
      if let some (i, s) ← domainOf k then return (.app (.constAt i [.tvar k, s]) head, s, doms)
    pure (head, ty, doms)
  | (a, aty) :: rest =>
    match ty with
    | .fn dom cod => do
      -- a kernel at points, `F_{\{1,2\}}(1-x_1,x_2)`: the kernel at the sequence whose first
      -- terms are the points (the others `0`); each point must lie in the interval
      if let .fn .real pt := dom then
        if let some _ ← intervalOf pt then
          if aty != dom && (aty == .real || aty == pt) then
            let all := (a, aty) :: rest
            let pts ← all.mapM fun (x, xty) => coerce x xty pt
            let parts := pts.map fun p => match p with
              | .guard g v => (some g, v)
              | v => (none, v)
            let dflt ← coerce (.num 0) .real pt
            let dflt := match dflt with | .guard _ v => v | v => v
            let k := parts.length
            let body := (List.range k).foldr (fun i acc =>
              Tm.cases (.eq (.loc 0) (.num (i + 1))) (shift 1 0 ((parts[i]?.map (·.2)).getD dflt)) acc) (shift 1 0 dflt)
            let sq := Tm.lam .real .tt body
            let gs := parts.filterMap (·.1)
            let applied := Tm.app head sq
            let applied := gs.foldr (fun g acc => Tm.guard g acc) applied
            return (applied, cod, [])
      -- `f(U)` of a map and a set of elements of its domain: the image, where the vocabulary
      -- has one for the maps of this type (the maps between two types that the article binds)
      if aty != dom && aty == .fn dom .prop && rest.isEmpty then
        ensureMaps ty
        if (← method ty (.fn w!"@image")).isSome then
          let (t, t') ← callMethod ty (.fn w!"@image") [head, a]
          return (t, t', [])
      -- (`f(e)` of a map and an unordered pair of elements of its domain, `\pi(e)` for an edge `e`)
      if aty != dom && rest.isEmpty then
        if let some (t, t') ← pairImage head dom cod a aty then return (t, t', [])
      -- `f(C)` of a map on the domain of a set `A` and a set `C` of objects of the type
      -- around it: the image of the elements of the domain that are in `C`. It is meaningful
      -- where `C` is a subset of `A`: every object in `C` is an element of the domain
      if let .tvar k := dom then
        if let some (ci, .tvar x) ← domainOf k then
          if aty == .fn (.tvar x) .prop && rest.isEmpty then
            ensureMaps ty
            if (← method ty (.fn w!"@image")).isSome then
              let incl : Tm := .constAt ci [.tvar k, .tvar x]
              let inC : Tm := .lam (.tvar k) .tt (.app (shift 1 0 a) (.app incl (.loc 0)))
              let (t, t') ← callMethod ty (.fn w!"@image") [head, inC]
              let within : Tm := .all (.tvar x) (.imp (.app (shift 1 0 a) (.loc 0))
                (.ex (.tvar k) (.eq (.app incl (.loc 0)) (.loc 1))))
              -- (a set of elements of a domain, where the map goes into one: the set of the
              -- objects that they are)
              let (t, t') ← match cod with
                | .tvar k' => do
                  match ← domainOf k' with
                  | some (ci', s') =>
                    let ity : Ty := .fn (.tvar k') s'
                    ensureMaps ity
                    callMethod ity (.fn w!"@image") [.constAt ci' [.tvar k', s'], t]
                  | none => pure (t, t')
                | _ => pure (t, t')
              return (.guard within t, t', [])
      -- (`N(0)` of a function that the article defines on `\mathbb{R}^n`: at the zero vector)
      let zero ← match a, aty, doms.head? with
        | .num 0, .real, some (some p) => if dom == .real then pure none else zeroOfSize dom (Tm.subst a 0 p)
        | _, _, _ => pure none
      let a' ← match zero with
        | some z => pure z
        | none => coerce a aty dom
      let applied := Tm.app head a'
      let guarded := match doms.head? with
        -- (the domain is about this argument: its own place in it is `a'`)
        | some (some p) => Tm.guard (applyPred (Tm.subst a' 0 p) a') applied
        | _ => applied
      let guarded := match measGuard (← get).vocab.intervals ty a' with
        | some g => Tm.guard g guarded
        | none => guarded
      applyArgs guarded cod (domsAfter a' (doms.drop 1)) rest
    | _ => do
      let hasMul (t : Ty) : M Bool := do
        pure ((← ownTy t) && ((← get).vocab.methods.any fun m => m.ty == t && m.op == .mul))
      let mulA ← hasMul aty
      let mulT ← hasMul ty
      -- a number before an element of a vocabulary's type with a product: `2(v+w)`
      if ty == .real && rest.isEmpty && mulA then do
        let h' ← coerce head .real aty
        let (t, t') ← callMethod aty .mul [h', a]
        pure (t, t', [])
      -- a real number applied to one argument is a product
      else if ty == .real && rest.isEmpty then do
        let a' ← coerce a aty .real
        pure (.mul head a', .real, [])
      -- (so is an element of a vocabulary's type with a product, `c(v+w)`, `a(b+1)`)
      else if rest.isEmpty && (aty == ty || aty == .real) && mulT then do
        let a' ← coerce a aty ty
        let (t, t') ← callMethod ty .mul [head, a']
        pure (t, t', [])
      -- (an element of a sort with an application of its own that a formula gives, `F^{\mathrm{op}}(X)`
      -- of a functor: the application of the argument's type, `methodsOf`; and of a type of the
      -- article with one and of its morphisms, `F(X)(Y)` of an object `F(X)` of a category of
      -- functors, `F(f)(Y)` of a morphism)
      else if rest.isEmpty && (match ty with | .tapp (.tapp (.tcon _) _) _ => true | .tvar _ => true | .tapp (.tcon _) (.tvar _) => true | _ => false) &&
          ((← methodsOf ty .call).any fun (_, cty) => match cty with | .fn _ (.fn a' _) => a' == aty | _ => false) then do
        let some (c, cty) := (← methodsOf ty .call).find? (fun (_, cty) => match cty with | .fn _ (.fn a' _) => a' == aty | _ => false)
          | fail E.type
        pure (Tm.app (.app c head) a, resultTy 2 cty, [])
      -- (and an element of one type acting on one of another: `Q(2y)` of a matrix and a vector)
      else if rest.isEmpty && (← ownTy ty) && (← ownTy aty) then do
        let (t, t') ← arith .mul (head, ty) (a, aty)
        pure (t, t', [])
      else fail E.type

/-- The type `t` if it is one with a product whose elements are not applied to anything. -/
def elementTy (t : Ty) : M (Option Ty) := do
  match t with
  | .fn _ _ | .real | .prop => pure none
  -- (not of a type whose elements are applied, `p(x)^2` of a polynomial, `\sigma(i)^2` of a
  -- permutation: the square of the value)
  | _ => if (← ownTy t) && (← get).vocab.methods.any (fun m => m.ty == t && m.op == .mul) &&
      (← method t .call).isNone then pure (some t) else pure none

/-- The type of `h` if it is an element of a type with a product, so that `h(a)` may be a
product (`applyArgs`): a variable or a constant, a term of a family of them, the value of a map,
a power, or a product of such elements by juxtaposition. -/
def elementHead (sc : Scope) : Nat → MT → M (Option Ty)
  | 0, _ => pure none
  | fuel + 1, h => do
    let elem (t : Ty) : M (Option Ty) := elementTy t
    let nameTy (n : Codes) : M (Option Ty) := do
      match lookupLocal sc n with
      | some (_, t) => pure (some t)
      | none => pure ((← lookupGlob n).map (·.2.ty))
    let value (t : Option Ty) : M (Option Ty) := match t with
      | some (.fn _ c) => elem c
      | _ => pure none
    match h with
    | .id n => match ← nameTy n with
      | some t => elem t
      | none => pure none
    | .sub (.id k) _ => match (← (match symKey h with | some key => nameTy key | none => pure none)) with
      | some t => elem t
      | none => value (← nameTy k)
    | .app g [_] => match ← elementHead sc fuel g with
      | some t => pure (some t)
      | none => match g with
        | .id n => value (← nameTy n)
        | _ => pure none
    | .sup b _ => elementHead sc fuel b
    | .mul _ y => elementHead sc fuel y
    | _ => pure none

/-- Is `h(a)` a product, for `h` of the type `t` (`elementHead`) and `a` of the type `a?`: `a` is
of the same type or a number, or `t` has an addition (its elements are scalars; `g(x)` for a group
that acts on the type of `x` is the action, and `g(x)^2` the square of its value)? -/
def multiplies (t : Ty) (a? : Option Ty) : M Bool := do
  match a? with
  | none => pure false
  | some a => do
    if a == t || a == .real then return true
    if (match a with | .fn _ _ | .prop => true | _ => false) then return false
    pure ((← get).vocab.methods.any fun m => m.ty == t && m.op == .add)

/-- Apply a head of type `ty` to arguments (`applyArgs`); a definition of the article about
types that it binds is taken at the types of its arguments (`globAtArgs`). -/
def applyAllD (head : Tm) (ty : Ty) (doms : List (Option Tm)) (args : List (Tm × Ty)) :
    M (Tm × Ty × List (Option Tm)) := do
  -- `f(x,y)` of a map of the product of two types: its value at the pair
  let args ← match ty, args with
    | .fn (.tvar k) _, [(a, aty), (b, bty)] =>
      if aty == .tvar k then pure args else
      (match ← pairsOf k, ← pairConsts with
      | some (ta, tb), some (_, _, cM, _) => do
        let a' ← coerce a aty ta
        let b' ← coerce b bty tb
        pure [(Tm.app (.app (.constAt cM [.tvar k, ta, tb]) a') b', Ty.tvar k)]
      | _, _ => pure args)
    | _, _ => pure args
  -- (`$f(1,2)$` of a function of one real variable is no product `$f(1)\cdot2$`)
  let rec places : Nat → Ty → Option Nat
    | 0, _ => none
    | f + 1, t => match t with
      | .fn .real b => (places f b).map (· + 1)
      | .real => some 0
      | _ => none
  if args.length > 1 && args.all (·.2 == .real) then
    if let some n := places 64 ty then
      if 0 < n && n < args.length then
        fail E.finding (w!"the function has " ++ (if n == 1 then w!"one real variable" else w!"fewer variables") ++
          w!", and it is written here with more arguments: write a product with $\\cdot$, or say of how many variables the function is ($f\\colon\\mathbb{R}^2\\to\\mathbb{R}$)")
  match head with
  | .glob i =>
    let (h, ty', doms') ← globAtArgs i ty doms (args.map (·.2))
    applyArgs h ty' doms' args
  | _ => applyArgs head ty doms args

def applyAll (head : Tm) (ty : Ty) (doms : List (Option Tm)) (args : List (Tm × Ty)) : M (Tm × Ty) := do
  let (t, ty, _) ← applyAllD head ty doms args
  pure (t, ty)

/-- The standard functions (`\exp`, `\log`, …) as heads, with their domains:
`\log` on `(0,\infty)`, `\tan` where `\cos` is not zero. -/
def builtinFn (n : Codes) : Option (Tm × Ty × List (Option Tm)) :=
  let fn (k : RealFn) (dom : Option Tm) := some (Tm.prim (.realFn k), Ty.real ⟶ .real, [dom])
  if n == w!"\\exp" then fn .exp none
  else if n == w!"\\log" then fn .log (some (.lam .real .tt (.lt (.num 0) (.loc 0))))
  else if n == w!"\\sin" then fn .sin none
  else if n == w!"\\cos" then fn .cos none
  else if n == w!"sgn" || n == w!"\\sgn" || n == w!"sign" then
    -- the sign: 1, -1 or 0
    some (.lam .real .tt (.cases (.lt (.num 0) (.loc 0)) (.num 1)
      (.cases (.lt (.loc 0) (.num 0)) (.neg (.num 1)) (.num 0))), Ty.real ⟶ .real, [none])
  else if n == w!"@factorial" then
    some (.prim .factorial, Ty.real ⟶ .real, [some (.lam .real .tt (.app (.prim .isNat) (.loc 0)))])
  else if n == w!"@binom" then
    some (.prim .binom, Ty.real ⟶ .real ⟶ .real,
      [some (.lam .real .tt (.app (.prim .isNat) (.loc 0))), some (.lam .real .tt (.app (.prim .isNat) (.loc 0)))])
  else if n == w!"@floor" then some (.prim .floor, Ty.real ⟶ .real, [none])
  else if n == w!"@ceil" then some (.prim .ceil, Ty.real ⟶ .real, [none])
  else if n == w!"\\tan" then
    fn .tan (some (.lam .real .tt (.not (.eq (.app (.prim (.realFn .cos)) (.loc 0)) (.num 0)))))
  else none

/-- The number of elements of the set `p` of real numbers: defined only when it is finite. -/
def cardTm (p : Tm) : Tm := .the .real (.app (.app (.prim .cardIs) (shift 1 0 p)) (.loc 0))

/-! The marks of the signs `|x|` of a number, `|A|` of a set and `\|x\|`, for a sentence that is not read and gives the sign a meaning of its own (`let $|A|$
denote the measure of $A$`). They are in `St.usedUnread` for the whole article and in `St.unreadLocal` for a result and its proof. -/

def markAbs : Codes := w!"@own|x|"
def markCard : Codes := w!"@own|A|"
def markNorm : Codes := w!"@own\\|x\\|"

/-- A finding where an earlier sentence, which is not read, gives the sign of the mark `k` another meaning than `usual`. -/
def usualSign (k usual : Codes) : M Unit := do
  let st ← get
  if st.usedUnread.contains k || st.unreadLocal.any fun (e, m) => m == k && (e == st.curEnv || st.curProved == some e) then
    fail E.final (w!"an earlier sentence, which is not read, says what $" ++ k.drop 4 ++ w!"$ means, and here the sign would be " ++ usual ++
      w!": take another name or sign for it, there and here")

/-- `|A|` of a set, its number of elements, and `|x|` of a number. -/
def barsTm (a : Tm) (ty : Ty) : M (Tm × Ty) := do
  if ty == .fn .real .prop then
    usualMeaning w!"|A|"
    usualSign markCard w!"the number of elements of a set"
    pure (cardTm a, .real)
  else
    let x ← asReal (a, ty)
    usualMeaning w!"|x|"
    usualSign markAbs w!"the absolute value"
    pure (.abs x, .real)

/-- `x ∣ y` for integers: `y = x·k` for an integer `k`. -/
def dvdTm (x y : Tm) : Tm :=
  let isInt (t : Tm) : Tm := .app (.prim .isInt) t
  .and (isInt x) (.and (isInt y)
    (.ex .real (.and (isInt (.loc 0)) (.eq (shift 1 0 y) (.mul (shift 1 0 x) (.loc 0))))))

/-- `\gcd(a,b)`: the natural number that divides `a` and `b` and that every common
divisor divides (`\gcd(0,0)=0`); defined for integers. -/
def gcdTm (a b : Tm) : Tm :=
  let isInt (t : Tm) : Tm := .app (.prim .isInt) t
  .guard (.and (isInt a) (isInt b))
    (.the .real (.and (.app (.prim .isNat) (.loc 0))
      (.and (dvdTm (.loc 0) (shift 1 0 a)) (.and (dvdTm (.loc 0) (shift 1 0 b))
        (.all .real (.imp (.and (dvdTm (.loc 0) (shift 2 0 a)) (dvdTm (.loc 0) (shift 2 0 b)))
          (dvdTm (.loc 0) (.loc 1))))))))

/-- `\operatorname{lcm}(a,b)`: the natural number that `a` and `b` divide and that divides
every common multiple (`\operatorname{lcm}(0,b)=0`); defined for integers. -/
def lcmTm (a b : Tm) : Tm :=
  let isInt (t : Tm) : Tm := .app (.prim .isInt) t
  .guard (.and (isInt a) (isInt b))
    (.the .real (.and (.app (.prim .isNat) (.loc 0))
      (.and (dvdTm (shift 1 0 a) (.loc 0)) (.and (dvdTm (shift 1 0 b) (.loc 0))
        (.all .real (.imp (.and (dvdTm (shift 2 0 a) (.loc 0)) (dvdTm (shift 2 0 b) (.loc 0)))
          (dvdTm (.loc 1) (.loc 0))))))))

/-- Standard constants and sets: `\pi`, `\emptyset`, `\mathbb{R}` and its rays. -/
def builtinConst (n : Codes) : Option (Tm × Ty) :=
  if n == w!"\\pi" then some (.prim .pi, .real)
  -- (Euler's number, where the article has a letter `e` and a function `\exp` of its own, `UprightE`)
  else if n == w!"\\mathrm e" then some (.app (.prim (.realFn .exp)) (.num 1), .real)
  else if n == w!"\\emptyset" || n == w!"\\varnothing" then some (.lam .real .tt (.not .tt), .fn .real .prop)
  else if n == w!"\\mathbb{R}" then some (.lam .real .tt .tt, .fn .real .prop)
  else if n == w!"\\mathbb{Z}" then some (.lam .real .tt (.app (.prim .isInt) (.loc 0)), .fn .real .prop)
  -- the rational numbers: `x·q = p` for integers `p` and `q ≠ 0`
  else if n == w!"\\mathbb{Q}" then
    some (.lam .real .tt (.ex .real (.ex .real (.and (.app (.prim .isInt) (.loc 1))
      (.and (.app (.prim .isInt) (.loc 0)) (.and (.not (.eq (.loc 0) (.num 0)))
        (.eq (.mul (.loc 2) (.loc 0)) (.loc 1))))))), .fn .real .prop)
  -- the natural numbers include 0, as in mathlib (`\mathbb{N}_0` says so explicitly)
  else if n == w!"\\mathbb{N}" || n == w!"\\mathbb{N}_0" then
    some (.lam .real .tt (.app (.prim .isNat) (.loc 0)), .fn .real .prop)
  else if n == w!"\\mathbb{R}_{>0}" then some (.lam .real .tt (.lt (.num 0) (.loc 0)), .fn .real .prop)
  -- (`\mathbb{R}_+` where the article does not say that it is `(0,\infty)`)
  else if n == w!"\\mathbb{R}_{\\ge0}" || n == w!"\\mathbb{R}_+" then some (.lam .real .tt (.le (.num 0) (.loc 0)), .fn .real .prop)
  else none

/-- The ray that a name for a set of real numbers stands for: `some true` for the positive numbers, `some false` for the nonnegative ones. What the article says of
the name counts, and without that its usual meaning. -/
def rayNamed (st : St) (n : Codes) : Option Bool :=
  let own : List Nat := (st.globs.zipIdx.filter fun (g, i) => g.key == n && !g.family && visibleIn st i).map (·.2)
  let value : Option Tm := match own.getLast? with
    | some i => st.values[i]?
    | none => if n == w!"\\mathbb{R}_{++}" then (builtinConst w!"\\mathbb{R}_{>0}").map (·.1) else (builtinConst n).map (·.1)
  match value with
  | some (.lam .real .tt (.lt (.num 0) (.loc 0))) => some true
  | some (.lam .real .tt (.le (.num 0) (.loc 0))) => some false
  | _ => none

/-- An index: one of the index names, or a letter the article declares to be an integer. -/
def isIndex (st : St) (v : Codes) : Bool := Grammar.isIndexNamed v || st.letters.contains v

/-- `x` is an integer, for a variable named `v` that the article declares to be one
(otherwise no condition). -/
def declaredInt (st : St) (v : Codes) (x : Tm) : Tm :=
  if st.letters.contains v then .app (.prim .isInt) x else .tt

/-- Whether the letter `v` (`N`, `n_0`) occurs in a formula. -/
def mentionsLetter (v : Codes) : Nat → MT → Bool
  | 0, _ => true
  | f + 1, m => symKey m == some v || (MT.children m).any (mentionsLetter v f)

/-- Whether a condition without the letter `v`, or one that says that something is at least `v` (`n\ge v`), or several of them. -/
def fromLetter (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m =>
    let free (x : MT) : Bool := !mentionsLetter v 64 x
    let is (x : MT) : Bool := symKey x == some v
    match m with
    | .conj xs => xs.all (fromLetter v f)
    | .land x y => fromLetter v f x && fromLetter v f y
    | .chain x rs => ((x :: rs.map (·.2)).zip rs).all fun (a, (r, b)) =>
        (free a && free b) || ((r == .ge || r == .gt) && is b && free a) || ((r == .le || r == .lt) && is a && free b)
    | m => free m

/-- Whether the domain of a quantified letter does not have the letter `v`, or begins at it (`n\ge v`). -/
def rangeFrom (v : Codes) (d : MT) : Bool :=
  let free (x : MT) : Bool := !mentionsLetter v 64 x
  match (Math.aloneOf d).1 with
  | .ival lo hi _ _ | .interval lo hi => (symKey lo == some v || free lo) && free hi
  | d => free d

/-- Whether a statement about `v` stays true for a larger `v`: it has the letter only as the beginning of ranges that it takes all of
(`$|a_n-a|<\varepsilon$ for all $n\ge v$`). Then there is such a real number `v` where there is such an integer, or such a natural
number, and the text need not say which is meant. -/
def onlyStarts (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m =>
    if !mentionsLetter v 64 m then true else
    match m with
    | .quant true vs d b => !vs.contains v && rangeFrom v d && onlyStarts v f b
    | .quant false vs d b => !vs.contains v && !mentionsLetter v 64 d && onlyStarts v f b
    | .limp p q => fromLetter v 16 p && onlyStarts v f q
    | .land p q | .lor p q => onlyStarts v f p && onlyStarts v f q
    | .conj xs => xs.all (onlyStarts v f)
    | _ => false

/-- The letter of `vs` that the words bind without saying over what it ranges (`for all $x\in A$ and $B$`), where the text has introduced it as an
object that is no number (`Let $B$ be a set of real numbers.`). A number may have the letter of the terms of a sequence or of a list: `$a$` beside
`$(a_n)$`, `$x$` beside `$x_1,\dots,x_n$`. -/
def otherObject (st : St) (vs : List Codes) : Option Codes :=
  let terms (n : Codes) : Bool := st.infSeqs.any (·.2 == n) || st.seqs.any (·.1 == n) || st.families.any (·.2.1 == n)
  -- (in the second reading of a sentence, `St.asElements`, its letters are elements of a type: `x` of a hypothesis and `x` of the claim)
  let element (v : Codes) : Bool := st.asElements.any (·.2.2.contains v)
  vs.find? fun v => !terms v && !element v && ((st.envBinders.any fun b => b.name == v && b.ty != .real) ||
    (st.textLetters.contains v && st.fixed.any fun (_, b) => b.name == v && b.ty != .real))

/-- The finding about such a letter. -/
def otherObjectText (v : Codes) : Codes :=
  w!"the text has introduced $" ++ v ++ w!"$ as an object that is no number, and here the words bind $" ++ v ++
    w!"$ again without saying what it is: say what $" ++ v ++ w!"$ is here, or use another letter"

/-- Note letters that the sentence takes for numbers, and of which no word says what they are (`St.unsaid`). A letter that the article declares has its kind
from there. -/
def noteUnsaid (vs : List Codes) : M Unit := modify fun st => { st with unsaid := (vs.filter fun v => !st.letters.contains v).reverse ++ st.unsaid }

/-- Whether the sentence says by the place of the letter `v` that it is an integer: at the index of a sequence or a list of the text, `$a_k=0$`, or of the sentence itself,
`$x_1,\dots,x_k$`, or as the argument of a function on the integers or the natural numbers, `$f(k)=0$` (`Doc.placedLetters`). -/
def placedInteger (st : St) (v : Codes) : Bool :=
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  let whole (d : MT) : Bool := match d with | .id r => r == w!"\\mathbb{Z}" || r == w!"\\mathbb{N}" | _ => false
  st.sentWords.contains (w!"@whole" ++ v) || st.sentWords.any fun w =>
    let x := (w.drop 6).take 1
    w.drop 7 == v && ((w.take 6 == w!"@index" && (st.seqs.any (·.1 == x) || st.infSeqs.any fun (e, n) => n == x && here e)) ||
      (w.take 6 == w!"@value" && (st.sigDoms.any (fun (e, h, d, _) => h == x && here e && whole d) || st.argDoms.any fun (e, h, d) => h == x && here e && whole d)))

/-- Whether the sentence itself writes a bound `$k<0$` or `$k\ne0$` on the letter `v`, and nothing in it says whether `v` is an integer (`Doc.placedLetters`). An assumption of an
earlier sentence has been judged there. -/
def signOpen (st : St) (v : Codes) : Bool := st.sentWords.contains (w!"@bound" ++ v) && !placedInteger st v

/-- Why the bound `d` alone does not say what its letters `vs` are (`Math.aloneIssue`). As `$k>0$` and `$k\ne0$`, `$k<0$` is written for an integer and for a real constant
(`signOpen`). -/
def aloneWhy (st : St) (vs : List Codes) (d : MT) : Option Codes := (Math.aloneIssue vs d).orElse fun _ =>
  match d, vs.find? Math.isIndexLetter with
  | .ival (.neg (.id lo)) (.num 0) _ true, some v =>
    if lo == w!"\\infty" && (v.head? == some 107 || v.head? == some 109) && signOpen st v then
      some (w!"$" ++ v ++ w!"<0$ alone is written for an integer and for a real constant: write $" ++ v ++ w!"\\le-1$ for an integer, or say a real number $" ++ v ++ w!"$")
    else none
  | _, _ => none

/-- Whether the running text says of the index letter `v` that it is a number, and not that it is an integer: `Throughout, $n$ is a real number.` Not where the result has introduced the letter itself,
and not where its place in the sentence says that it is an integer (`$a_n>0$ for all $n\ge1$`). -/
def saidReal (st : St) (v : Codes) : Bool :=
  -- (`predSaysInt`)
  let rec whole : Nat → Tm → Bool
    | 0, _ => false
    | f + 1, t => match t with
      | .and p q => whole f p || whole f q
      | .app (.lam _ _ p) (.loc 0) => whole f p
      | .app (.prim .isInt) (.loc 0) | .app (.prim .isNat) (.loc 0) => true
      | _ => false
  Math.isIndexLetter v && st.textLetters.contains v && !st.letters.contains v && !placedInteger st v && !(st.opened.any fun o => o.name == v && (o.env == st.curEnv || st.curProved == some o.env)) &&
    ((st.fixed.map (·.2)).find? fun b => b.name == v).any fun b => b.ty == .real && match b.pred with
      | some (.lam _ _ p) => !whole 64 p
      | some _ => false
      | none => true

/-- Whether the letters `vs` of a bound alone are real numbers by the running text (`saidReal`): `for every $n>1$` after `Throughout, $n$ is a real number.` `none` where it says so of none of them. -/
def realAgain (vs : List Codes) (d : MT) : M (Option Bool) := do
  let st ← get
  if Math.isBareDomain d || (Math.sharedWith d).isSome || !vs.any (saidReal st) then return none
  if let some w := vs.find? fun v => Math.isIndexLetter v && !saidReal st v then
    let v := (vs.find? (saidReal st)).getD []
    fail E.final (w!"an earlier sentence says that $" ++ v ++ w!"$ is a real number, $" ++ w ++ w!"$ names an integer, and one bound introduces both: give each its own")
  pure (some true)

/-- The finding about a letter that the words of a range bind again, where an earlier sentence says what it is. -/
def boundAgainText (v : Codes) : Codes :=
  let q := w!"$" ++ v ++ w!"$"
  w!"an earlier sentence says what " ++ q ++ w!" is, and the words that bind " ++ q ++ w!" again do not say whether this holds here too: say here what " ++ q ++
    w!" is (for every integer " ++ q ++ w!"), or leave the range out if the statement is about the " ++ q ++ w!" from before"

/-- Whether the letter `v`, which a bound alone binds again inside a statement (`for all $x>0$ and $y>0$`, `If $f(x)>0$ for all $x>0$, …`), is an integer by what an earlier sentence says
of it. The letter is what it was, as in the first range of a claim (`Doc.rangeAnew`). Where that sentence says more of it (`Let $p$ be a prime.`, `Let $x\in A$.`), and where it is one of the
running text, the bound does not say whether this holds here too. So it is with `for all $x$` without a bound. `none`: no earlier sentence introduces the letter as a number; one that a claim
has bound ends with it (`If $x$ is an integer, then …`). `d` is the bound and `fs` are the formulas under it: every claim reads the assumptions before it again, and there the answer is the one that
was given where the assumption was made (`St.settled`), whatever the letter means now. Where the same bound has got the other answer in an assumption, the two are not told apart. -/
def heldSort (v : Codes) (d : MT) (fs : List MT) : M (Option Bool) := do
  let st ← get
  if st.letters.contains v then return none
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  let sameAll (xs ys : List MT) : Bool := xs.length == ys.length && (xs.zip ys).all fun (x, y) => Math.sameTerm 64 x y
  let before := st.settled.filter fun x => here x.env && x.name == v && Math.sameTerm 64 x.bound d
  if !st.assuming then if let some x := before.find? fun x => sameAll x.under fs then return x.int
  let isV (b : BindInfo) : Bool := b.name == v && b.ty == .real
  let ofClaim (b : BindInfo) : Bool := match st.opened.find? fun o => here o.env && o.name == v with
    | some o => o.how != .byLet
    | none => st.openBinders.contains b
  let own := (st.envBinders.reverse.find? isV).filter (!ofClaim ·)
  let ofText := if st.textLetters.contains v && !Math.isIndexLetter v then (st.fixed.map (·.2)).find? isV else none
  -- (`0`: a bound, `1`: an integer, `2`: more; the letter is `.loc 0` to `.loc k`: the argument of the condition, and the variable that has it)
  let rec sorts : Nat → Nat → Tm → List Nat
    | 0, _, _ => [2]
    | f + 1, k, t =>
      let isIt (p : Tm) : Bool := match p with | .loc j => decide (j ≤ k) | _ => false
      match t with
      | .tt => []
      | .app (.prim .isInt) p | .app (.prim .isNat) p => if isIt p then [1] else [2]
      | .and p q => sorts f k p ++ sorts f k q
      | .app (.lam _ _ t) p => if isIt p then sorts f (k + 1) t else [2]
      | .lt p q | .le p q | .eq p q | .not (.eq p q) => if isIt p || isIt q then [0] else [2]
      | _ => [2]
  -- (`none`: the bound does not say it)
  let answer : Option (Option Bool) := match own.orElse fun _ => ofText with
    | none => some none
    | some b =>
      let said : List Nat := match b.pred with
        | some (.lam _ _ t) => sorts 64 1 t
        | some _ => [2]
        | none => []
      -- (`$a_n>0$ for all $n\ge1$` after `Let $n$ be a real number.`: the index of a sequence is an integer)
      if placedInteger st v && !said.contains 1 then some none else
      if said.contains 2 || (own.isNone && said.contains 1) || (Math.isBareDomain d && !said.isEmpty && !Math.isIndexLetter v) then none else some (some (said.contains 1))
  let some int := answer | fail E.stop (boundAgainText v)
  let whole (k : Option Bool) : Bool := k.getD (Math.isIndexLetter v)
  if before.any fun x => whole x.int != whole int then fail E.stop (boundAgainText v)
  if st.assuming then modify fun st => { st with settled := { env := st.curEnv, name := v, bound := d, under := fs, int } :: st.settled }
  pure int

/-- The domain of the quantified variables `vs` without the mark of a bound alone (`for all
$n\ge1$`, `Math.alone`), and whether they are integers: index letters are, others are real
numbers. A bound that does not say it is a finding (`aloneWhy`); a letter that the
article declares has its kind from there (`declaredInt`). -/
def aloneDom (vs : List Codes) (dom : MT) : M (MT × Bool) := do
  let (d, isAlone) := Math.aloneOf dom
  if !isAlone then return (dom, false)
  if Math.isBareDomain d || (Math.sharedWith d).isSome then
    if let some v := otherObject (← get) vs then fail E.finding (otherObjectText v)
  let declared := (← get).letters
  if vs.all declared.contains then return (if (Math.sharedWith d).isSome then Math.unstatedReals else d, false)
  if (← realAgain vs d).isSome then return (d, false)
  noteUnsaid vs
  -- (`p'` beside `Throughout, $p$ denotes an integer.`: the convention is about `p` alone)
  if let some v := vs.find? fun v => Math.isMarked v && declared.contains (Math.markBase v) then
    fail E.finding (w!"the text declares what $" ++ Math.markBase v ++ w!"$ is, and does not say what $" ++ v ++ w!"$ is: say it here (an integer $" ++
      v ++ w!"$)")
  -- (a letter that nothing explains may be explained by another wording, whose quantifier stands before it)
  if let some why := aloneWhy (← get) vs d then fail (if Math.isUnstatedReals d then E.finding else E.final) why
  pure (d, vs.all Math.isIndexLetter)

/-- What letters are that nothing introduces (`x` in `for all $x$`, `for all $x>0$` and `If $x^2=0$, …`): real numbers, `none`; in the second
reading of a sentence with such letters (`St.asElements`), the elements of a type of the article. Index letters and the letters that the article
declares have their kind from there. -/
def elementType (vs : List Codes) : M (Option Ty) := do
  noteUnsaid vs
  let st ← get
  if vs.isEmpty || vs.any (fun v => Math.isIndexLetter v || st.letters.contains v) then return none
  match st.asElements with
  | some (ty, _, ws) =>
    if vs.all ws.contains then
      set { st with elementsMade := vs ++ st.elementsMade }
      return some ty
  | none => pure ()
  set { st with lettersMade := vs.reverse ++ st.lettersMade }
  return none

/-- What the letters of a set of numerals (`for all $x\in\{0,1\}$`) and of a map without a domain (`$x\mapsto2x$`) are, as `elementType` says: a real number,
`none`, and in the second reading of the sentence an element of a type of the article. The letters are noted in `St.lettersOpen`. -/
def openType (vs : List Codes) : M (Option Ty) := do
  let st ← get
  let made := st.lettersMade
  let ty ← elementType vs
  modify fun st' => { st' with lettersMade := made, lettersOpen := (if ty.isSome || vs.isEmpty || vs.any (fun v => Math.isIndexLetter v || st.letters.contains v)
    then st.lettersOpen else vs.reverse ++ st.lettersOpen) }
  pure ty

/-- Note a letter that words without a noun introduce (`for every nonzero $x$`) and that is read as a real number (`elementType`). -/
def noteLetter (v : Codes) : M Unit := do
  noteUnsaid [v]
  let st ← get
  if st.asElements.isNone && !Math.isIndexLetter v && !st.letters.contains v then set { st with lettersMade := v :: st.lettersMade }

/-- Where the terms of a symbol that have a letter in a subscript or as an argument exist. -/
inductive ValueRange where
  /-- A list `x_1,\ldots,x_n`: the integers from the first index to the last. -/
  | list (lo hi : MT)
  /-- A family that a result binds (`For every integer $n\ge1$ let $a_n$ be …`): the type of the index, its letter
  and the conditions on it. -/
  | family (ty : Ty) (n : Codes) (conds : List MT)
  /-- A symbol that the article defines (`For $t>0$, let $c_t\coloneqq …$`): the type of the index or the argument and the
  domain of the definition, where the letter is bound. -/
  | defined (ty : Ty) (dom : Tm)
  /-- An infinite sequence: the natural numbers, from the number of its first term on. -/
  | nat (first : Nat)
  /-- A map with a domain that the article writes (`f\colon(0,\infty)\to\mathbb{R}`). -/
  | set (d : MT)
  /-- A map of a set of pairs: it does not say where one of the two letters lies. -/
  | tuples
  /-- A map of all elements of a type (of all real numbers: also a function of which the text gives no domain). -/
  | total (ty : Ty)

/-- Whether two ranges are the same as the article writes them. -/
def ValueRange.same : ValueRange → ValueRange → Bool
  | .list a b, .list c d => Math.sameTerm 32 a c && Math.sameTerm 32 b d
  | .family t n cs, .family t' n' cs' => t == t' && cs.length == cs'.length &&
      (cs.zip cs').all fun (a, b) => Math.sameTerm 32 a (MT.substId n' (.id n) 32 b)
  | .defined t d, .defined t' d' => t == t' && d == d'
  | .nat a, .nat b => a == b
  | .set d, .set d' => Math.sameTerm 32 d d'
  | .total t, .total t' => t == t'
  | _, _ => false

/-- A numeral or a real letter of the scope `sc`, below one more letter `loc 0`. -/
def endTerm (sc : Scope) : MT → Option Tm
  | .num n => some (.num n)
  | .neg (.num n) => some (.neg (.num n))
  | .frac (.num p) (.num q) => if q == 0 then none else some (.div (.num p) (.num q))
  | .id v => (lookupLocal sc v).bind fun (j, ty) => if ty == .real then some (.loc (j + 1)) else none
  | _ => none

/-- Whether a condition speaks of its local `k`. -/
def saysOf (k : Nat) (c : Tm) : Bool := Tm.subst (.num 0) k c != Tm.subst (.num 1) k c

/-- What the binders in force say of the letters of the scope `sc`, where these letters stand outside the others of the scope: `0<a` after `Let $a>0$`. -/
def scopeFacts (sc : Scope) : M (List Tm) := do
  let bs := (← get).envBinders
  let inner := sc.length - bs.length
  if (sc.drop inner).map (·.1) != (bs.map (·.name)).reverse then return []
  pure (bs.zipIdx.flatMap fun (b, j) => match b.pred with
    | some p => sureFacts [Tm.shift (inner + bs.length - 1 - j) 0 (.app p (.loc 0))]
    | none => [])

/-- What an interval of the article says of its element `loc 0`, where its ends are numerals or real letters of the scope `sc`: `0\le x` for `[0,\infty)`. -/
def intervalFacts (sc : Scope) (d : MT) : Option (List Tm) :=
  let bounds (lo hi : MT) (lopen ropen : Bool) : Option (List Tm) := do
    let below ← if isInfty false lo then some [] else (endTerm sc lo).map fun a => [if lopen then Tm.lt a (.loc 0) else .le a (.loc 0)]
    let above ← if isInfty true hi then some [] else (endTerm sc hi).map fun b => [if ropen then Tm.lt (.loc 0) b else .le (.loc 0) b]
    some (below ++ above)
  match d with
  | .ival lo hi lopen ropen => bounds lo hi lopen ropen
  | .interval lo hi => bounds lo hi false false
  | .tuple [lo, hi] => bounds lo hi true true
  | _ => none

/-- Whether a condition asks that an integral exists: `f` is integrable between `0` and `x`. -/
def asksIntegral : Nat → Tm → Bool
  | 0, _ => false
  | f + 1, c => match c with
    | .app (.app (.app (.prim .intervalIntegrable) _) _) _ | .app (.app (.prim .integrableOn) _) _ => true
    | .app (.prim .ae) _ => true
    | .and p q | .or p q | .imp p q => asksIntegral f p || asksIntegral f q
    | _ => false

/-- What a range of real numbers says of its element `loc 0`: an interval, or the domain of a definition. -/
def ValueRange.facts (sc : Scope) : ValueRange → Option (List Tm)
  | .set d => intervalFacts sc d
  | .defined .real p => some (((factsOf (.app p (.loc 0))).filter (· != .tt)).filter (saysOf 0))
  | _ => none

/-- Whether all elements `loc 0` of the range lie in the other one, by their bounds. `hs`: what else is known of the element and of the letters of the scope `sc`
around it. With `lax`, as far as numbers say it: that an integral exists is left as a condition of the claim. -/
def ValueRange.within (sc : Scope) (vals hs : List Tm) (r r' : ValueRange) (lax : Bool := false) : Bool :=
  match r.facts sc, r'.facts sc with
  | some a, some b => b.all fun c => (lax && asksIntegral 32 c) || surely vals 24 (hs ++ a.flatMap fun c => sureFacts [c]) c
  | _, _ => false

/-- Whether two ranges are written with the same bounds (`[0,\infty)`, and `t\ge0` for a definition). -/
def ValueRange.alike (sc : Scope) (r r' : ValueRange) : Bool :=
  r.same r' || match r.facts sc, r'.facts sc with
    | some a, some b => a.all b.contains && b.all a.contains
    | _, _ => false

/-- Whether two ranges are one set, by the way the article writes them or by their bounds (`x\ge0` and `0\le2x`). -/
def ValueRange.agrees (sc : Scope) (vals hs : List Tm) (r r' : ValueRange) : Bool :=
  r.same r' || (r.within sc vals hs r' && r'.within sc vals hs r)

/-- Whether the range says something of the letter: not the one of an infinite sequence or of a function on all real numbers. -/
def ValueRange.says : ValueRange → Bool
  | .nat _ => false
  | .total t => t != .real
  | _ => true

/-- The factors of a product of sets, `A\times B`, `A^2`. -/
def setFactors : Nat → MT → List MT
  | 0, d => [d]
  | f + 1, d => match d with
    | .app (.id t) xs => if t == w!"\\times" then xs.flatMap (setFactors f) else [d]
    | .sup a (.num n) => if 1 < n && n ≤ 8 then List.replicate n a else [d]
    | _ => [d]

/-- The distance of an index from the letter `v`: `v+1`, `v-2`. -/
def offsetOf (v : Codes) : MT → Option Int
  | .id w => if w == v then some 0 else none
  | .add (.id w) (.num c) | .add (.num c) (.id w) => if w == v then some c else none
  | .minus (.id w) (.num c) => if w == v then some (-(c : Int)) else none
  | _ => none

/-- Where a letter lies: among the integers from `lo` to `hi`, in a set as the article writes it, or in a type, with the
domain of a definition (a term where the letter is bound). -/
inductive ValueBase where
  | ints (lo hi : MT)
  | set (d : MT)
  | type (ty : Ty) (dom : Option Tm)

/-- What a letter ranges over that the text gives without a domain, and the conditions on it, formulas of the letter. -/
structure ValueDomain where
  base : ValueBase
  conds : List MT := []

/-- Dots as a term of a list, `\max\{x_1,\dots,x_n\}`. -/
def dotsTerm : MT → Bool
  | .id n => [w!"\\dots", w!"\\ldots", w!"\\cdots", w!"\\dotsc", w!"\\dotsb", w!"\\dotso"].contains n
  | _ => false

/-- The exponent mentions an index. -/
def indexExp (e : MT) : Bool := (mtIds 32 e).any Grammar.isIndexNamed

/-- The conjuncts of a statement. -/
def conjunctsOf : Nat → Tm → List Tm
  | f + 1, .and p q => conjunctsOf f p ++ conjunctsOf f q
  | _, t => [t]

/-- The value of a predicate at the letter `loc 0`. -/
def atLetter : Tm → Tm
  | .lam _ .tt b => Tm.subst (.loc 0) 0 b
  | p => .app p (.loc 0)

/-- What the predicate `p` says of the letter `loc 0` that the condition `known` does not say: the domain of a definition beyond a
bound of the text (`for all $x>0$`). -/
def newConditions (known p : Tm) : List Tm :=
  let ks := conjunctsOf 64 known
  (conjunctsOf 64 (atLetter p)).filter fun c => c != .tt && !ks.contains c

/-- Whether the predicate of a binder of a number (`fun x => …`) says that it is an integer, or
(`natural`) a natural number: `x ∈ ℕ`, or `x ∈ ℤ` with a lower bound `c ≤ x` or `c < x` by a
numeral (`Let $n\ge0$ be an integer.`, `a positive integer $n$`). -/
def predSaysInt (natural : Bool) : Tm → Bool
  | .lam _ _ body =>
    let cs := conjunctsOf 64 body
    let nat := cs.any (· == .app (.prim .isNat) (.loc 0))
    let int := nat || cs.any (· == .app (.prim .isInt) (.loc 0))
    let lower := cs.any fun c => match c with
      | .le (.num _) (.loc 0) | .lt (.num _) (.loc 0) => true
      | _ => false
    if natural then nat || (int && lower) else int
  | _ => false

/-- Whether an exponent is an integer, or (`natural`) a natural number, by its letters: built
from numerals and from letters that the result or the running text binds as such numbers (its
`Let`), with `+` and products (and, for an integer, `-`). A letter bound otherwise, or another
formula, is neither (`false`). -/
def intExp (natural : Bool) : Nat → MT → M Bool
  | 0, _ => pure false
  | _ + 1, .num _ => pure true
  | _ + 1, .id v => do
    let st ← get
    pure ((((st.envBinders ++ st.fixed.map (·.2)).find? fun b => b.name == v && b.ty == .real).bind (·.pred)).map
      (predSaysInt natural) |>.getD false)
  | f + 1, .add x y | f + 1, .mul x y => do pure ((← intExp natural f x) && (← intExp natural f y))
  | f + 1, .minus x y => do pure (!natural && (← intExp natural f x) && (← intExp natural f y))
  | f + 1, .neg x => do pure (!natural && (← intExp natural f x))
  | _ + 1, _ => pure false

/-- The exponent is written as a quotient (`x^{1/k}`, `x^{\frac{1}{2k}}`): a root, so a
real power, whatever letters it is built from. -/
def quotientExp : MT → Bool
  | .div _ _ | .frac _ _ => true
  | .neg x => quotientExp x
  | _ => false

/-- `a^p`: an integer power when the exponent is built from indices (`(-1)^{k+1}`,
`2^n`), defined for every base (but `0` to a negative power); otherwise a real
power of a nonnegative base. -/
def powTm (a p : Tm) (integer : Bool) : M (Tm × Ty) :=
  if integer then
    pure (.guard (.and (.app (.prim .isInt) p) (.or (.not (.eq a (.num 0))) (.le (.num 0) p)))
      (.app (.app (.prim .zpow) a) p), .real)
  else pure (.guard (.le (.num 0) a) (.app (.app (.prim .rpow) a) p), .real)

/-- `⊤`, possibly as the membership in all real numbers. -/
def isTrue : Tm → Bool
  | .tt => true
  | .app (.lam _ _ .tt) _ => true
  | _ => false

/-- Pointwise inclusion `a ⊆ b` of two predicates of the same (curried) type. -/
def setSub (ty : Ty) (a b : Tm) : Tm :=
  match ty with
  | .fn t1 (.fn t2 .prop) =>
    .all t1 (.all t2 (.imp (.app (.app (shift 2 0 a) (.loc 1)) (.loc 0))
      (.app (.app (shift 2 0 b) (.loc 1)) (.loc 0))))
  | .fn t1 .prop => .all t1 (.imp (.app (shift 1 0 a) (.loc 0)) (.app (shift 1 0 b) (.loc 0)))
  | _ => .tt

/-- `p`, with the definedness of `e` asserted where `p` stands: a bound on a norm
says that the norm is finite (in any context, also under a negation). -/
def definedAnd (e p : Tm) : Tm :=
  match Tm.defined e with
  | .tt => p
  | d => .and d p

/-- The argument types of a predicate type `t₁ → … → tₙ → Prop`. -/
def predArgs : Ty → Option (List Ty)
  | .prop => some []
  | .fn a b => (predArgs b).map (a :: ·)
  | _ => none

/-- The argument types and the result type of a function type. -/
def argTys : Ty → List Ty × Ty
  | .fn a b => let (as, r) := argTys b; (a :: as, r)
  | t => ([], t)

/-- The names of a formula that none of its sums, integrals, limits, maps, quantifiers and sets binds. A letter with a
number as subscript is one name (`x_1`), as in `mtIds`. -/
def openNames : Nat → List Codes → MT → List Codes
  | 0, _, _ => []
  | f + 1, bound, m =>
    let all (b : List Codes) (xs : List MT) : List Codes := xs.flatMap (openNames f b)
    let one (n : Codes) : List Codes := if bound.contains n then [] else [n]
    match m with
    | .id n => if n == [42] || n == [39] || n.head? == some 64 then [] else one n
    | .sub (.id k) (.num n) => if bound.contains k then [] else one (k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)
    | .sub (.id k) (.id [42]) => one (k ++ [95, 42])
    | .sup (.id k) (.id [42]) => one (k ++ [94, 42])
    | .hat (.id k) => one ([92] ++ w!"hat{" ++ k ++ [125]) ++ one k
    | .bigop _ v lo hi b | .int lo hi b v => all bound [lo, hi] ++ openNames f (v :: bound) b
    | .limit v t b => openNames f bound t ++ openNames f (v :: bound) b
    | .image e v d => openNames f bound d ++ openNames f (v :: bound) e
    | .quant _ vs d b => all (vs ++ bound) [d, b]
    | .mapsto p b => openNames f (mtIds 32 p ++ bound) b
    | .setOf p d cs => openNames f bound d ++ all (mtIds 32 p ++ bound) cs
    | .setCond p cs => all (mtIds 32 p ++ bound) cs
    | m => all bound (MT.children m)

/-- Whether one of the names is the letter `v`, or `v` with a number as subscript (a term `x_1` of a sequence `x`). -/
def nameAmong (names : List Codes) (v : Codes) : Bool :=
  names.contains v || names.any fun n => v.length + 1 < n.length && n.take (v.length + 1) == v ++ [95] &&
    (n.drop (v.length + 1)).all fun c => 48 ≤ c && c ≤ 57

/-- Whether the letter `v` stands in a formula other than as the base of a subscript (`x` in `x_k`). -/
def standsAlone (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .id w => w == v
    | .sub (.id _) i => standsAlone v f i
    | m => (MT.children m).any (standsAlone v f)

/-- Whether the letter `v` is a value in a formula: neither the base of a subscript nor what is applied (`d` in `0\le d\le1`, not in
`d(x,y)\le1`). -/
def standsAsValue (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .id w => w == v
    | .sub (.id _) i => standsAsValue v f i
    | .app (.id _) as => as.any (standsAsValue v f)
    | m => (MT.children m).any (standsAsValue v f)

/-- Whether a condition puts the letter `v`, or its absolute value, between two bounds: `a\le v\le b`, `|v|\le b`. -/
def betweenBounds (v : Codes) : MT → Bool
  | .chain x rs =>
    let up : Bool := rs.all fun r => r.1 == .le || r.1 == .lt
    let down : Bool := rs.all fun r => r.1 == .ge || r.1 == .gt
    let isLetter (m : MT) : Bool := match m with | .id w => w == v | _ => false
    let isSize (m : MT) : Bool := match m with | .abs m => isLetter m | _ => false
    (up || down) && ((rs.dropLast.any fun r => isLetter r.2) || (if up then (x :: rs.map (·.2)).dropLast else rs.map (·.2)).any isSize)
  | _ => false

/-- Whether a power of the letter `v` stands in a formula, `e^{-x}`. -/
def hasPowerOf (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => (match m with | .sup (.id w) _ => w == v | _ => false) || (MT.children m).any (hasPowerOf v f)

/-- `f,g\in\mathcal F` and `\lambda,\mu\ge0` among the conditions of a set: each of the variables before a
membership is in the same set, and each before a bound has it. -/
def expandMem : List MT → List MT
  | [] => []
  | c :: rest =>
    let rest' := expandMem rest
    let isName (m : MT) : Bool := match m with | .id _ | .sub (.id _) (.num _) => true | _ => false
    match rest' with
    | .chain x [(r, d)] :: _ =>
      if isName c && isName x && (r == .mem || r == .lt || r == .le || r == .gt || r == .ge) then .chain c [(r, d)] :: rest' else c :: rest'
    | _ => c :: rest'

/-- The letters that a condition of a set says to be elements of something (`x\in A`, `(x,y)\in D`, `\{x,y\}\in E`). -/
def memberLetters : MT → List Codes
  | .chain (.tuple xs) [(.mem, _)] | .chain (.finset xs) [(.mem, _)] => xs.flatMap fun x => match x with
    | .id _ | .sub (.id _) (.num _) => openNames 2 [] x
    | _ => []
  | .chain x [(.mem, _)] => match x with
    | .id _ | .sub (.id _) (.num _) => openNames 2 [] x
    | _ => []
  | _ => []

/-- The letters of the elements `e` of a set `\{e : conds\}` that the set may bind, in two groups.

The first are the set's own: the letters with a membership among the conditions (`x\in A`, `\{x,y\}\in E`), and those of an `e` that
is a letter or a tuple of letters. A letter of `e` that no condition names is none: the `a` of `\{x+a : x>0\}`, the `f` of
`\{f(x) : x>0\}` and the number `\pi` of `\{\pi k : k>0\}` are the text's. If one letter is left and the set has no other, the set
binds it. Otherwise the letters that are left are the second group: such a letter is the text's where the text has bound it (`n` of
`\{\frac kn : 0<k<n\}` after `Let $n$ be a positive integer`), and the set's where it has not. -/
def patLetters (pat : MT) (conds : List MT) : List Codes × List Codes :=
  let vs := (openNames 32 [] pat).eraseDups
  let single : Bool := match pat with
    | .id _ => true
    | .tuple xs => xs.all fun x => match x with | .id _ | .sub (.id _) (.num _) => true | _ => false
    | _ => false
  if single then (vs, []) else
  let cs := expandMem conds
  let members := cs.flatMap memberLetters
  let own := vs.filter members.contains
  let named := cs.flatMap (openNames 32 [])
  let left := vs.filter fun v => !own.contains v && nameAmong named v
  match own, left with
  | [], [v] => ([v], [])
  | _, _ => (own, left)

/-- Whether a condition of a set compares the index letter `v` with another letter among `ls`, a real number (`n` in
`\{(x,n) : |n|\le x\}`): it is a real number too. -/
def besideReal (st : St) (ls : List Codes) (conds : List MT) (v : Codes) : Bool :=
  let whole (v : Codes) : Bool := isIndex st v || conds.any fun c => match c with
    | .chain (.id w) [(.mem, .id d)] => w == v && (d == w!"\\mathbb{Z}" || d == w!"\\mathbb{N}")
    | _ => false
  conds.any fun c => match c with
    | .chain x rs => (x :: rs.map (·.2)).any (MT.mentions v 32) && ls.any fun w => !whole w && (x :: rs.map (·.2)).any (MT.mentions w 32)
    | _ => false

/-- The index letters that a set in the formula uses as real numbers (`besideReal`). They are real numbers in the other sets of the sentence too:
`\{(x(s),n) : 0<s<1,\ |n|\le y(s)\}\cup\{(1,n) : |n|\le1\}`. -/
def realLetters (st : St) : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m =>
    (match m with
      | .setCond pat conds =>
        let ls := (openNames 32 [] pat).eraseDups
        ls.filter fun v => isIndex st v && !(conds.flatMap memberLetters).contains v && besideReal st ls (expandMem conds) v
      | _ => []) ++ (MT.children m).flatMap (realLetters st f)

/-- The argument types of a real function of points of the vocabulary's types (a function
on the unit square, `[0,1]\to[0,1]\to\mathbb{R}`). Such a function has a value at every
point of its type, so that two of them are added, and one is multiplied by a number, value
by value. -/
def pointFn (ty : Ty) : M (Option (List Ty)) := do
  let (tys, res) := argTys ty
  if tys.isEmpty || res != .real then return none
  -- (a kernel, a function of a sequence of points: `F-F_{\{1\}}`, value by value)
  if let [.fn .real pt] := tys then
    if (← intervalOf pt).isSome then return some tys
  let ivs ← tys.mapM intervalOf
  pure (if ivs.all (·.isSome) then some tys else none)

/-- The sequence letter of the arguments `x_1,x_2` (`x_1,\dots,x_5`) of a kernel: a function of
the terms of a sequence `x` (the field `unitsquare`). -/
def kernelPattern (args : List MT) : Option Codes :=
  let term (a : MT) : Option Codes := match a with
    | .sub (.id x) (.num _) => some x
    | _ => none
  let letters := args.filterMap term
  let others := (args.filter fun a => (term a).isNone).filter fun a => match a with
    | .id d => d != w!"\\dots" && d != w!"\\ldots"
    | _ => true
  match letters with
  | x :: rest => if others.isEmpty && rest.all (· == x) then some x else none
  | [] => none

/-- `A ⊆ B` for predicates of any number of arguments. -/
def setSubN (tys : List Ty) (a b : Tm) : Tm :=
  let k := tys.length
  let args := (List.range k).map fun j => Tm.loc (k - 1 - j)
  let ap (t : Tm) := args.foldl Tm.app (shift k 0 t)
  tys.foldr (fun t acc => .all t acc) (.imp (ap a) (ap b))

def isPredTy : Ty → Bool
  | .fn _ .prop => true
  | .fn _ (.fn _ .prop) => true
  | _ => false

/-- `x ∈ p` for a set `p` of elements of type `a`: a number is the element of the set's own
structure that it names, where the vocabulary has such numbers (`0\notin B` for a subset of
a vector space: its zero; `1\in H` for a subgroup: its identity). -/
def memberOf (p : Tm) (x : Tm × Ty) (a : Ty) : M Tm := do
  if x.2 == .real && a != .real then
    if let some (c, _) ← method a .ofRealIn then
      return .app p (.app (.app c p) x.1)
  let x' ← coerce x.1 x.2 a
  pure (.app p x')

/-- A relation of two types that the article binds, by its words (`isomorphic to $v$`, a
modifier of types with a variable): the statement about the types `a` and `b`, with the
structures they were bound with. The words have a meaning for each kind of structure (of
groups, of rings, of modules over the same scalars): the one whose classes both types have,
if it is one. `none`: the vocabulary has no such words. `said`: the words, for a finding. -/
def typeRel (phrase : Phrase) (said : Codes) (a b : Nat) : M (Option Tm) := do
  let V := (← get).vocab
  let cands := V.generic.kindMods.filter (·.phrase == phrase)
  if cands.isEmpty then return none
  -- (of modules: over the ring of the scalars of the first)
  let scalars : List Ty := (← classesOf a).filterMap fun c => match c.conApp with
    | some (j, [s, _]) => if ((V.tycon? j).map (·.args)).any (!·.isEmpty) then some s else none
    | _ => none
  -- (each type of scalars in turn: a module over an algebra `A` and over its ring `R` has
  -- both, and a relation of it with `A` is over `R`)
  let mut fits0 : List Tm := []
  -- (the properties that the binders of the types state of them, `IsStrictOrderedRing R`, are
  -- looked at only where no meaning has the structures alone: a relation of two convex spaces
  -- over ordered rings)
  for withProps in [false, true] do
    if withProps && !fits0.isEmpty then continue
    for sc in (if scalars.isEmpty then [none] else scalars.map some) do
      let ofScalars ← match sc with
        | some (.tvar k) => do
          let ps ← propsOf k
          pure ((← classesOf k) ++ (if withProps then ps else []))
        | _ => pure []
      let pa ← propsOf a
      let pb ← propsOf b
      let have_ := (← classesOf a) ++ (← classesOf b) ++ ofScalars ++ (if withProps then pa ++ pb else [])
      fits0 := fits0 ++ cands.filterMap fun m => match m.pred with
        | .lam (.kind _) .tt (.lam (.kind _) .tt body) =>
          let t := body.instPars ([Ty.tvar a, .tvar b] ++ sc.toList)
          if t.anyTy Ty.hasPar then none
          else if (V.needsOf t).all (V.givesClass have_) then some t else none
        | _ => none
  let fits := fits0.eraseDups
  -- (two types with several such structures, of which one gives the others, two algebras
  -- over a field: the relation of that structure, `isomorphic` as algebras)
  let fits : List Tm := match fits.filter fun t => fits.all fun u => (V.needsOf u).all (V.givesClass (V.needsOf t)) with
    | [t] => [t]
    | _ => fits
  match fits with
  | [t] => pure (some t)
  | [] => fail E.finding ([34] ++ said ++ w!"\" is said of two types with the same kind of structure (" ++
      ((cands.map fun m => Codes.ofString ((((m.doc.splitOn ":").headD "").splitOn " (").headD "")).intersperse w!"; ").flatten ++ w!"), and " ++ (← tyName (.tvar a)) ++ w!" and " ++
      (← tyName (.tvar b)) ++ w!" were not both bound with one of them")
  | _ => fail E.finding ([34] ++ said ++ w!"\" has several meanings for " ++ (← tyName (.tvar a)) ++ w!" and " ++
      (← tyName (.tvar b)) ++ w!", which have several kinds of structure: say which is meant with a map (there is an isomorphism of groups $\\varphi\\colon G\\to H$)")

def relTm (r : Rel) (x y : Tm × Ty) : M Tm := do
  -- (a relation symbol without a meaning of its own, where the article gives it none)
  if let .named n := r then
    fail E.finding (w!"$" ++ n ++ w!"$ is the relation that a sentence binds with it (Let $" ++ n ++ w!"$ be a relation on $X$.) or that the article defines (Define a relation $" ++ n ++ w!"$ on $X$ by …), and here it is neither")
  -- (`G\cong H`: two types that the article binds are isomorphic)
  if r == .cong then
    match x, y with
    | (.lam (.tvar a) .tt .tt, .fn (.tvar _) .prop), (.lam (.tvar b) .tt .tt, .fn (.tvar _) .prop) =>
      match ← typeRel [PItem.w w!"isomorphic", PItem.w w!"to", PItem.v] w!"isomorphic to" a b with
      | some t => return t
      | none => fail E.unsupported
    | _, _ => fail E.finding (w!"`\\cong` is read between two types that sentences bind (two groups, two rings, two vector spaces over the same field): $G\\cong H$")
  -- (elements of a vocabulary's type: a real number among them is one of them, and
  -- an order is the type's method)
  if (← ownTy x.2) || (← ownTy y.2) then
    let t := if (← ownTy x.2) then x.2 else y.2
    if r == .eq || r == .ne then
      if let some e ← equalsNumber t x y then
        return if r == .eq then e else match e with | .guard c p => .guard c (.not p) | p => .not p
    let a ← coerce x.1 x.2 t true
    let b ← coerce y.1 y.2 t true
    let hasEq := ((← get).vocab.methods.any fun m => m.ty == t && m.op == .eq)
    match r with
    | .eq => if hasEq then return (← callMethod t .eq [a, b]).1 else return .eq a b
    | .ne => if hasEq then return .not (← callMethod t .eq [a, b]).1 else return .not (.eq a b)
    | .le => return (← callMethod t .le [a, b]).1
    | .lt => return (← callMethod t .lt [a, b]).1
    | .ge => return (← callMethod t .le [b, a]).1
    | .gt => return (← callMethod t .lt [b, a]).1
    | _ => pure ()
  -- (functions of points of the vocabulary's types, on the same points: an order between
  -- them is the order of their values at every point, `W\le C\le M`)
  if let some tys ← pointFn x.2 then
    if x.2 == y.2 && (r == .le || r == .lt || r == .ge || r == .gt) then
      let n := tys.length
      let val (t : Tm) : Tm := (List.range n).foldl (fun acc i => .app acc (.loc (n - 1 - i))) (Tm.shift n 0 t)
      let body := match r with
        | .le => Tm.le (val x.1) (val y.1)
        | .lt => Tm.lt (val x.1) (val y.1)
        | .ge => Tm.le (val y.1) (val x.1)
        | _ => Tm.lt (val y.1) (val x.1)
      return tys.foldr (fun t acc => Tm.all t acc) body
  -- (such a function and a number: at every point, `f\ge0` for `f\colon[0,1]\to\mathbb{R}`)
  if r == .le || r == .lt || r == .ge || r == .gt then
    let fnOrd (fx c : Tm × Ty) (flip : Bool) : M (Option Tm) := do
      match ← pointFn fx.2 with
      | some tys =>
        if c.2 != .real then return none
        let n := tys.length
        let val := (List.range n).foldl (fun acc i => Tm.app acc (.loc (n - 1 - i))) (Tm.shift n 0 fx.1)
        let cv := Tm.shift n 0 c.1
        let (l, rr) := if flip then (cv, val) else (val, cv)
        let body := match r with
          | .le => Tm.le l rr
          | .lt => Tm.lt l rr
          | .ge => Tm.le rr l
          | _ => Tm.lt rr l
        pure (some (tys.foldr (fun t acc => Tm.all t acc) body))
      | none => pure none
    if let some t ← fnOrd x y false then return t
    if let some t ← fnOrd y x true then return t
  -- (set functions on the square of an interval type, such as couplings: equal as measures,
  -- that is, on every measurable set, `\gamma=\gamma_T`)
  if (r == .eq || r == .ne) && x.2 == y.2 then
    if let some iv := (← get).vocab.intervals.find? fun iv => x.2 == .fn (.fn iv.ty (.fn iv.ty .prop)) .real then
      let set2 : Ty := .fn iv.ty (.fn iv.ty .prop)
      let body := Tm.all set2 (.imp (.app (.const iv.measurable2) (.loc 0))
        (.eq (.app (Tm.shift 1 0 x.1) (.loc 0)) (.app (Tm.shift 1 0 y.1) (.loc 0))))
      return if r == .eq then body else .not body
  -- (a function of points or of a sequence and a number: `F_\emptyset=0` at every point)
  if r == .eq && x.2 != y.2 then
    let fnNum (f c : Tm × Ty) : M (Option Tm) := do
      match ← pointFn f.2 with
      | some tys =>
        if c.2 != .real then return none
        let n := tys.length
        let val := (List.range n).foldl (fun acc i => Tm.app acc (.loc (n - 1 - i))) (Tm.shift n 0 f.1)
        pure (some (tys.foldr (fun t acc => Tm.all t acc) (.eq val (Tm.shift n 0 c.1))))
      | none => pure none
    if let some t ← fnNum x y then return t
    if let some t ← fnNum y x then return t
  -- (`e=\{u,v\}` of an unordered pair `e`)
  let x : Tm × Ty ← if x.2 == y.2 then pure x else match ← asPair x.1 x.2 y.2 with
    | some p => pure (p, y.2)
    | none => pure x
  let y : Tm × Ty ← if x.2 == y.2 then pure y else match ← asPair y.1 y.2 x.2 with
    | some p => pure (p, x.2)
    | none => pure y
  -- (`A\cap B=\emptyset` of sets of other objects: the empty set of their kind)
  let isEmpty (t : Tm) : Bool := match t with | .lam .real .tt (.not .tt) => true | _ => false
  let x : Tm × Ty ← if x.2 != y.2 && isEmpty x.1 then pure (← coerce x.1 x.2 y.2, y.2) else pure x
  let y : Tm × Ty ← if x.2 != y.2 && isEmpty y.1 then pure (← coerce y.1 y.2 x.2, x.2) else pure y
  -- (`\{1\}\subseteq K`, `K\ne\{1\}` of a set of elements of a type that the article binds:
  -- the numerals as elements of the type)
  let x : Tm × Ty ← if numeralsFor x y then pure (← coerce x.1 x.2 y.2, y.2) else pure x
  let y : Tm × Ty ← if numeralsFor y x then pure (← coerce y.1 y.2 x.2, x.2) else pure y
  match r with
  | .eq =>
    if x.2 == y.2 then pure (.eq x.1 y.1)
    else pure (.eq (← asReal x) (← asReal y))
  | .ne =>
    if x.2 == y.2 then pure (.not (.eq x.1 y.1))
    else pure (.not (.eq (← asReal x) (← asReal y)))
  | .le => pure (.le (← asReal x) (← asReal y))
  | .lt => pure (.lt (← asReal x) (← asReal y))
  | .ge => pure (.le (← asReal y) (← asReal x))
  | .gt => pure (.lt (← asReal y) (← asReal x))
  | .dvd =>
    -- (`a\mid b` of elements of a type with the method `@dvd`: divisibility in a monoid)
    let t := if x.2 != .real then x.2 else y.2
    if t != .real then
      match ← method t (.fn w!"@dvd") with
      | some (c, _) => pure (Tm.app (.app c (← coerce x.1 x.2 t)) (← coerce y.1 y.2 t))
      | none => pure (dvdTm (← asReal x) (← asReal y))
    else pure (dvdTm (← asReal x) (← asReal y))
  | .ndvd => do
    let a ← asReal x; let b ← asReal y
    pure (.and (.app (.prim .isInt) a) (.and (.app (.prim .isInt) b) (.not (dvdTm a b))))
  | .subset => if isPredTy x.2 && x.2 == y.2 then pure (setSub x.2 x.1 y.1) else fail E.type
  | .supset => if isPredTy x.2 && x.2 == y.2 then pure (setSub x.2 y.1 x.1) else fail E.type
  | .psubset => if isPredTy x.2 && x.2 == y.2 then pure (.and (setSub x.2 x.1 y.1) (.not (.eq x.1 y.1))) else fail E.type
  | .psupset => if isPredTy x.2 && x.2 == y.2 then pure (.and (setSub x.2 y.1 x.1) (.not (.eq x.1 y.1))) else fail E.type
  | _ => fail E.unsupported

def conjAll : List Tm → Tm
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conjAll ps)

/-- `∀` over a list of binders (innermost last), with domain hypotheses. -/
def forallBinders : List (Codes × Ty × Option Tm) → Tm → Tm
  | [], body => body
  | (n, t, p) :: bs, body =>
    let inner := forallBinders bs body
    -- a threshold of a smallness condition (`@c…`) is existential
    if n.head? == some 64 then
      match p with
      | some p => .ex t (.and p inner)
      | none => .ex t inner
    else
    match p with
    | some p => .all t (.imp p inner)
    | none => .all t inner

/-- Pointwise set equality of two predicates of the same (curried) type. -/
def setEq (ty : Ty) (a b : Tm) : Tm :=
  match ty with
  | .fn t1 (.fn t2 .prop) =>
    .all t1 (.all t2 (.iff (.app (.app (shift 2 0 a) (.loc 1)) (.loc 0))
      (.app (.app (shift 2 0 b) (.loc 1)) (.loc 0))))
  | .fn t1 .prop => .all t1 (.iff (.app (shift 1 0 a) (.loc 0)) (.app (shift 1 0 b) (.loc 0)))
  | _ => .eq a b

/-- A closed numeric bound: numerals, their negations and quotients. -/
def constMT : MT → Option Tm
  | .num n => some (.num n)
  | .neg x => (constMT x).map .neg
  | .frac x y | .div x y => do some (.div (← constMT x) (← constMT y))
  | _ => none

/-- A closed end of an interval domain; `none` for an infinite end, which must be
open (`[0,\infty)`, not `[0,\infty]`). -/
def constEnd (upper isOpen : Bool) (m : MT) : M (Option Tm) :=
  if isInfty upper m then (if isOpen then pure none else fail E.unsupported)
  else match constMT m with
    | some t => pure (some t)
    | none => fail E.unsupported

/-- The point-free subject: a term substituted for unapplied functions on its type. -/
abbrev PF := Option (Tm × Ty)

/-- Definition `i` applied to its implicit parameters, if it has any. -/
def withImplicit (sc : Scope) (i : Nat) (g : Glob) : M (Tm × Ty × List (Option Tm)) := do
  match ← implicitArgs sc i with
  | [] => pure (.glob i, g.ty, g.doms)
  | as => applyAllD (.glob i) g.ty g.doms as

/-- A definition whose formula does not say simply for which arguments it is meant (`St.openDoms`), at words that need it. -/
def openDomainText (g : Codes) : Codes :=
  w!"the text does not say where $" ++ g ++ w!"$ is defined: its formula has a function with a smaller domain than the line inside an integral, a sum or a set, " ++
    w!"whose range depends on the argument. Give the range in the definition ($F(x)=\\int_0^x f(t)\\,dt$ for $x\\in[0,1]$)"

/-- What the definitions of the article say of the next arguments of `t`, a definition at some of its first arguments (`f` at the letters of the
result that it depends on, `f_n`): the type of `t`, and the domains, each written where the argument itself is `loc 0` (`domsAfter`). -/
def restDoms (st : St) : Nat → Tm → Option (Ty × List (Option Tm))
  | 0, _ => none
  | f + 1, t => match t with
    | .glob i => (st.globs[i]?).map fun g => (g.ty, g.doms)
    | .guard _ e => restDoms st f e
    | .app g a => match restDoms st f g with
      | some (.fn _ ty, ds) => some (ty, domsAfter a (ds.drop 1))
      | _ => none
    | _ => none

/-- A subscript that is a letter, a numeral, or a sum, a difference or a product of such, as a number. -/
def plainIndex (sc : Scope) : Nat → MT → Option Tm
  | 0, _ => none
  | f + 1, m => match m with
    | .num n => some (.num n)
    | .id v => match lookupLocal sc v with
      | some (i, .real) => some (.loc i)
      | _ => none
    | .add a b => match plainIndex sc f a, plainIndex sc f b with
      | some a, some b => some (.add a b)
      | _, _ => none
    | .minus a b => match plainIndex sc f a, plainIndex sc f b with
      | some a, some b => some (.sub a b)
      | _, _ => none
    | .mul a b => match plainIndex sc f a, plainIndex sc f b with
      | some a, some b => some (.mul a b)
      | _, _ => none
    | .neg a => (plainIndex sc f a).map .neg
    | _ => none

/-- Where the member `f_n` of the family `f` is defined, by the definition of the family: what it says of the point `loc 0`, of type `a`, with which
the scope `sc` begins. -/
def memberDomain (sc : Scope) (a : Ty) (f : Codes) (ix : MT) : M (List Tm) := do
  let some (i, gl) ← lookupFam f | return []
  if !gl.family then return []
  let st ← get
  let own := sc.drop 1
  let (_, ty, doms) ← withImplicit own i gl
  let ixs := match ix with | .tuple xs => xs | x => [x]
  let rec after : List MT → Ty → List (Option Tm) → Option (Ty × List (Option Tm) × Bool)
    | [], ty, ds => some (ty, ds, true)
    | x :: xs, .fn _ ty, ds => match plainIndex own 8 x with
      | some y => after xs ty (domsAfter y (ds.drop 1))
      | none => match after xs ty (domsAfter (.num 0) (ds.drop 1)) with
        | some (ty, ds, _) => some (ty, ds, false)
        | none => none
    | _ :: _, _, _ => none
  match after ixs ty doms with
  | some (.fn a' _, ds, known) =>
    if a' != a then return [] else
    match ds with
    | some p :: _ => do
      if st.openDoms.contains i then fail E.stop (openDomainText f)
      -- (a subscript of another form: the domain may depend on it)
      if !known then fail E.unsupported
      pure [.app p (.loc 0)]
    | _ => do
      if st.openDoms.contains i then fail E.stop (openDomainText f)
      pure [.tt]
  | _ => pure []

/-- The subscripts of a member of a family: `n` of `f_n`, `m` and `n` of `f_{m,n}`. -/
def subscripts : MT → List MT
  | .tuple xs => xs
  | x => [x]

/-- The type of the members with `n` subscripts of a family of type `ty`. -/
def memberType : Nat → Ty → Option Ty
  | 0, ty => some ty
  | n + 1, .fn _ ty => memberType n ty
  | _, _ => none

/-- What the signature of the letter `g`, `g\colon[0,1]\to\mathbb{R}`, says of the point `loc 0`, of type `a`, with which the scope `sc` begins. `ixs`
are the subscripts of a member of the family `g`: the domain in `g_n\colon[0,n]\to\mathbb{R}` is that of the member with this letter alone. -/
def signatureDomain (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (a : Ty) (g : Codes) (ixs : List MT) : M (List Tm) := do
  let st ← get
  match st.sigDoms.find? fun (e, h, _, _) => h == g && (e == st.curEnv || st.curProved == some e) with
  | some (_, _, d, _) =>
    let place (v : Codes) : Nat := (lookupLocal sc v).elim 0 (·.1)
    -- (the letter with which the signature counts, and one that the text has introduced behind the family: that letter, or another one with its name)
    let index : Option Codes := (st.families.find? fun (e, h, _, _) => h == g && (e == st.curEnv || st.curProved == some e)).map (·.2.2.1)
    let counted := (openNames 64 [] d).filter fun v => index == some v || (lookupLocal sc v).isSome && place v < place g
    if !ixs.isEmpty && counted.any fun v => !ixs.any fun x => match x with | .id w => w == v | _ => false then
      fail E.finding (w!"the domain of a member of $" ++ g ++ w!"$ depends on its index: say for which arguments the sentence speaks of this member " ++
        w!"(`$f_{n+1}(x)\\ge0$ for every $x\\in[0,n+1]$`)")
    tryCatch (do pure [← mem sc (.loc 0, a) d]) fun (e : Err) => do
      let isType : Bool := st.envBinders.any fun b => b.name == e.detail && (match b.ty with | .kind _ => true | _ => false)
      if a == .real || (e.code == E.undefined && !isType) then throw e
      set st
      pure [.tt]
  | none => pure [.tt]

/-- Where the functions are defined that the expressions `ms` are written with (`f`, `f+g`, `f'`, `2f`; of `g\circ f`, the function `f`): what
the signature or the definition of each says of the point `loc 0`, of type `a`, with which the scope `sc` begins. A function that is applied,
`f(1)`, is a number. `mem` reads the membership in a set that the article writes. -/
def fnDomains (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (a : Ty) : Nat → List MT → List Tm → M (List Tm)
  | _, [], acc => pure acc
  | 0, _ :: _, _ => fail E.unsupported
  | f + 1, m :: rest, acc =>
    let name : Option Codes := match m with
      | .id _ | .sub _ _ | .hat _ => symKey m
      | _ => none
    match name, m with
    | some g, _ => do
      let st ← get
      let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
      let own : List Tm ← match lookupLocal sc g with
        | some (_, .fn a' _) =>
          if a' != a then pure [] else
          if st.infSeqs.any fun (e, k) => k == g && here e then pure [.tt] else signatureDomain mem sc a g []
        | some _ => pure []
        | none =>
          match ← lookupGlob g with
          | some (i, gl) => do
            if st.openDoms.contains i then fail E.stop (openDomainText g)
            -- (the letters that the definition depends on are those of the scope around the point: `domsAfter`)
            let (_, ty, doms) ← withImplicit (sc.drop 1) i gl
            pure (match ty, doms.head? with
              | .fn a' _, some (some p) => if a' == a then [.app p (.loc 0)] else []
              | .fn a' _, _ => if a' == a then [.tt] else []
              | _, _ => [])
          | none => match m with
            | .sub h ix => match symKey h with
              | some h => match ((lookupLocal sc h).bind fun (_, ty) => memberType (subscripts ix).length ty : Option Ty) with
                -- (a family that a sentence introduces: `Let $f_n\colon[0,1]\to\mathbb{R}$ be a function for every integer $n\ge1$.`)
                | some (.fn a' _) => if a' == a then signatureDomain mem sc a h (subscripts ix) else pure []
                | _ => memberDomain sc a h ix
              | none => pure []
            | _ => pure []
      fnDomains mem sc a f rest (acc ++ own)
    | none, .app (.id c) [_, h] => fnDomains mem sc a f (if c == w!"\\circ" then h :: rest else rest) acc
    | none, .app _ _ => fnDomains mem sc a f rest acc
    -- (a member with a compound index, `f_{2c}`, `f_{n+1}`: what the definition says of the index is no condition on the argument)
    | none, .sub h ix =>
      match symKey h with
      | some g => do
        let member : Option (Option Ty) := (lookupLocal sc g).map fun (_, ty) => memberType (subscripts ix).length ty
        match member with
        | some (some (.fn a' _)) => fnDomains mem sc a f rest (acc ++ (← if a' == a then signatureDomain mem sc a g (subscripts ix) else pure []))
        | some _ => fnDomains mem sc a f (MT.children m ++ rest) acc
        | none =>
          if (← lookupFam g).any (·.2.family) then fnDomains mem sc a f rest (acc ++ (← memberDomain sc a g ix))
          else fnDomains mem sc a f (MT.children m ++ rest) acc
      | none => fnDomains mem sc a f (MT.children m ++ rest) acc
    | none, m => fnDomains mem sc a f (MT.children m ++ rest) acc

/-- What a domain says of its point `loc 0` makes it smaller than the line. The numbers of the terms of a sequence are no such domain. -/
def isSmaller : Tm → Bool
  | .tt => false
  | .app (.prim .isNat) (.loc 0) => false
  | .and (.app (.prim .isNat) (.loc 0)) _ | .and (.app (.prim .isInt) (.loc 0)) _ => false
  | _ => true

/-- A word of the vocabulary about a function on the whole line (`twice differentiable`) that the text says of a function on a
smaller domain: it would say more than the text, so it is refused. -/
def wholeLineText (words : List Codes) : Codes :=
  w!"`" ++ (words.intersperse [32]).flatten ++
    w!"` is said of a function on the whole line, and this function has a smaller domain: Leanify does not read it on the domain. Bind the function on $\\mathbb{R}$, or state the property on the domain in a formula"

/-- Words about the inverse of a function on the line (`invertible`, `the inverse of $f$`), of a function whose signature has a smaller codomain. -/
def ontoLineText (words : List Codes) : Codes :=
  w!"`" ++ (words.intersperse [32]).flatten ++
    w!"` is said of a function onto $\\mathbb{R}$, and the signature of this function has a smaller codomain: say `bijective`, which is from its domain onto its codomain, or write the values of its inverse function ($f^{-1}(y)$)"

/-- Words with a blank between two of them, and none beside a hyphen. -/
def joinedWords : List Codes → Codes
  | [] => []
  | [w] => w
  | a :: b :: r => a ++ (if a == [45] || b == [45] then [] else [32]) ++ joinedWords (b :: r)

/-- Words as a finding prints them: the vocabulary has them in small letters, `riemann integrable`. -/
def shownWords (words : List Codes) : Codes :=
  let names := [w!"riemann", w!"lebesgue", w!"lipschitz", w!"cauchy", w!"borel", w!"gaussian", w!"schwartz"]
  joinedWords (words.map fun w => match w with
    | c :: r => if names.contains w then (c - 32) :: r else w
    | [] => w)

/-- Words of the vocabulary about a function of a real variable (`convex`, `smooth`) that the text says of a sequence or of another
function on integers: refused, since the vocabulary says nothing of the terms. -/
def realVariableText (words : List Codes) : Codes :=
  w!"`" ++ shownWords words ++
    w!"` is said of a function of a real variable, and this function is defined on integers: state the property of its values in a formula"

/-- Words of the vocabulary about the terms of a sequence (`convergent`, `summable`) that the text says of a function on the line: refused, since
they would be said of its values at the natural numbers. -/
def ofTermsText (words : List Codes) : Codes :=
  w!"`" ++ shownWords words ++
    w!"` is said of a sequence, and this is a function on the line: name the sequence of its values, or state the property in a formula"

/-- `Riemann integrable` of a function on the line, on a half-line or on integers. -/
def riemannText : Codes :=
  w!"`Riemann integrable` is said of a function on a bounded interval: name the interval (`on $[a,b]$`), or write `integrable`"

/-- `a nonzero function`, `$f$ is nonzero`. -/
def nonzeroText : Codes :=
  w!"a nonzero function can be one that is not zero everywhere, or one that is zero nowhere: write `not identically zero`, or `nowhere zero`"

/-- The words of a phrase of the vocabulary, without its variables. -/
def phraseWords (p : Phrase) : List Codes := p.filterMap fun i => match i with
  | .w w => some w
  | _ => none

/-- Whether the term names the variable `loc j`. -/
def namesLoc (j : Nat) (t : Tm) : Bool := Tm.subst (.num 0) j t != Tm.subst (.num 1) j t

/-- The parts of a condition (`$p>1$ and $a$ is an integer`), and its forms where the grammar has several. -/
def clauseParts : Nat → Clause → List Clause
  | f + 1, .both cs => cs.flatMap (clauseParts f)
  | f + 1, .firstOf p q | f + 1, .orC p q | f + 1, .xorC p q => clauseParts f p ++ clauseParts f q
  | f + 1, .aliased _ c => clauseParts f c
  | _, .scoped m [] none none | _, .holds m => [.fact m]
  | _, c => [c]

/-- Whether a condition of one part names the letter `n`, as far as its form shows it. -/
def partNames (n : Codes) : Clause → Bool
  | .fact m => mentionsLetter n 64 m
  | .isA s np _ => mentionsLetter n 64 s || np.any fun c => match c with
    | .m ts | .d ts _ => (Grammar.readFormula ts).all (mentionsLetter n 64)
    | _ => false
  | .adjectives s as => mentionsLetter n 64 s || as.any fun a => a.2.any (mentionsLetter n 64)
  | .notions s _ _ => mentionsLetter n 64 s
  | .compare a _ b => mentionsLetter n 64 a || mentionsLetter n 64 b
  | .scoped m _ d _ => mentionsLetter n 64 m || d.any (mentionsLetter n 64)
  | .pred s _ o => (match s with | .math m => mentionsLetter n 64 m | _ => true) ||
      (match o with | .math m | .named _ (some m) => mentionsLetter n 64 m | _ => false)
  | _ => true

/-- Whether a condition names the letter `n`. -/
def clauseNames (n : Codes) (c : Clause) : Bool := (clauseParts 16 c).any (partNames n)

/-- Whether an assumption of one part may say of the letter `n` more than that it is a real number and how large it is (one in words that name it may). -/
def partSaysMore (n : Codes) : Clause → Bool
  | .fact (.chain x rs) =>
    let line (d : MT) : Bool := match d with
      | .ival .. => true
      | .id s | .sub (.id s) _ | .sup (.id s) _ => s == w!"\\mathbb{R}"
      | _ => false
    !(rs.all fun (r, d) => (r matches .lt | .le | .gt | .ge | .ne) || r == .mem && line d) && mentionsLetter n 64 (.chain x rs)
  | .isA s np neg =>
    let real : Bool := !neg && np.all fun c => match c with
      | .w w => [w!"a", w!"an", w!"real", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"number", w!"numbers"].contains (lower w)
      | _ => false
    !real && partNames n (.isA s np neg)
  | .compare .. => false
  | c => partNames n c

/-- Whether an assumption may say of the letter `n` more than that it is a real number and how large it is. -/
def saysMore (n : Codes) (c : Clause) : Bool := (clauseParts 16 c).any (partSaysMore n)

/-- Whether a condition says of the number `loc 0` that it is a quotient of two integers, or that it is none: `a rational number`, `an irrational number`. -/
def saysRational : Tm → Bool
  | .not p => saysRational p
  | .ex _ (.and _ (.ex _ (.and _ (.and _ (.eq (.loc 2) (.div (.loc 1) (.loc 0))))))) => true
  | _ => false

/-- Whether a letter is a real number by the text: what its result, or the sentence itself, says of it is at most how large it is, and whether it is rational. The condition of a letter
stands with its binder, or with the one of a letter after it (`If $p$ is a prime and $a$ is an integer, …`). A letter that only the words themselves introduce
(`If $a$ is a multiple of $b$, …`) is what they say. -/
def realByText (st : St) (n : Codes) : Bool :=
  let bs := st.newBinders.reverse ++ st.envBinders.reverse
  match bs.findIdx? (·.name == n) with
  | none => false
  | some k =>
    !((st.numbersMade ++ st.wordNumbers).contains (st.curEnv, n) && (bs[k]?).all (·.pred.isNone) && !(st.under ++ st.envHyps.map (·.clause)).any (clauseNames n)) &&
    ((bs[k]?).any fun (b : BindInfo) => b.ty == .real) && !st.envHyps.any (saysMore n ·.clause) && !st.under.any (saysMore n) &&
      (List.range (k + 1)).all fun (j : Nat) => match (bs[j]?).bind (·.pred) with
        | none => true
        | some (.lam _ _ p) => (Tm.conjuncts (betaDeep 64 p)).all fun c => match c with
          | .tt | .lt _ _ | .le _ _ | .not (.eq _ _) => true
          | c => if j == k then saysRational c else !namesLoc (1 + (k - j)) c
        | some _ => j != k

/-- The finding about a letter `v` that the text introduces as a real number, in words that are read of integers, or in a congruence (`cong`). -/
def ofIntegersText (v : Codes) (cong : Bool := false) : Codes :=
  let x : Codes := if v == w!"x" then w!"y" else w!"x"
  let k : Codes := if v == w!"k" then w!"m" else w!"k"
  w!"$" ++ v ++ w!"$ is introduced as a real number, and multiples, divisors and congruences are read of integers: say that $" ++ v ++
    w!"$ is an integer, or write the equation (" ++
    if cong then w!"$x-y=kt$ for some integer $k$, not $x\\equiv y\\pmod t$)" else w!"$" ++ x ++ w!"=" ++ k ++ v ++ w!"$ for some integer $" ++ k ++ w!"$)"

/-- `a multiple of $a$`, `divisible by $a$`, `congruent to $x$ modulo $a$` for a letter `a` that the text introduces as a real number: the words are read
of integers, and nothing says that `a` is one. -/
def integerArgs (p : Phrase) (args : List MT) : M Unit := do
  if !((phraseWords p).any [w!"multiple", w!"multiples", w!"divisible", w!"modulo"].contains) then return
  let st ← get
  for m in args do
    if let .id v := m then
      if realByText st v then fail E.stop (ofIntegersText v)

/-! ### Words about a set inside another one

`Let $A\subseteq\mathbb{N}$.`, `Let $K$ be a subgroup of $H$.` with a subgroup `H` of `G`: some words about `A` and `K` say one thing in the set that the text names
(`\mathbb{N}`, `H`) and another in everything around it (the real line, `G`). The vocabulary has the second meaning. Where the two differ, the sentence is not read, and
the finding names a wording for each. -/

/-- The words of a phrase of the vocabulary as text, without hyphens and variables: `of order at most`. -/
def saidWords (p : Phrase) : Codes := (((phraseWords p).filter (· != [45])).intersperse [32]).flatten

/-- Where the text puts the letter `k` of the statement that is read (`St.origins`), or a set of the article by its definition. -/
def originOf (st : St) (k : Codes) : Option Origin :=
  ((st.origins.find? fun ((e, n, _) : Nat × Codes × Origin) => n == k && (e == st.curEnv || st.curProved == some e)).map fun (x : Nat × Codes × Origin) => x.2.2).orElse fun _ =>
    if st.setOrigins.isEmpty then none else
    ((List.range st.globs.length).find? fun i => (st.globs[i]?).any (·.key == k) && visibleIn st i).bind (st.setOrigins.lookup ·)

/-- Notes where the text puts the letters `vs`; `none`: it does not say so. -/
def noteOrigin (vs : List Codes) (o : Option Origin) : M Unit := modify fun st =>
  { st with origins := (match o with | some o => vs.map fun v => (st.curEnv, v, o) | none => []) ++ (st.origins.filter fun e => !(e.1 == st.curEnv && vs.contains e.2.1)) }

/-- Notes that the text says the words `s` of the letter `k`. -/
def noteSaid (k s : Codes) : M Unit := modify fun st =>
  if k.isEmpty || s.isEmpty then st else
  { st with origins := st.origins.map fun (e, n, o) =>
      if n == k && (e == st.curEnv || st.curProved == some e) && !o.said.contains s then (e, n, { o with said := s :: o.said }) else (e, n, o) }

/-- Whether the words `s` stand in the text `t`, and not behind an adverb that belongs to them (`dense` in `nowhere dense`, `closed` in `locally closed`). -/
def hasWords (t s : Codes) : Bool :=
  let t := 32 :: t ++ [32]
  let s := 32 :: s ++ [32]
  (List.range t.length).any fun i => s.isPrefixOf (t.drop i) && ![w!"ly", w!"where", w!" non"].any (·.isSuffixOf (t.take i))

/-- Whether the text says the words `s` also of the set into which it has put an object. Then they are meant in the structure around that set:
`If $A$ is bounded above and $B\subseteq A$, then $B$ is bounded above.` -/
def saidAround (st : St) (o : Origin) (s : Codes) : Bool :=
  match o.inside with
  | some (.id n) => !s.isEmpty && (originOf st n).any fun o' => o'.said.any (hasWords · s)
  | _ => false

/-- Whether a compact set of objects of the type `t` is closed: of numbers, and of points of `\mathbb{R}^n`. -/
def compactIsClosed (st : St) (t : Ty) : Bool :=
  match t with
  | .real => true
  | .base k => (st.vocab.types[k]?).any [w!"\\mathrm{Vec}", w!"\\mathbb{C}"].contains
  | _ => false

/-- Where a set lies that the article defines by the formula, and what it is: in `[0,1]` for `\{x\in[0,1]:…\}`; a closed interval for `[0,1]`. -/
def originOfSet : MT → Option Origin
  | .setOf _ d _ => some { isSet := true, inside := some d }
  | .interval _ _ => some { words := [w!"closed", w!"interval"], isSet := true }
  | .ival lo hi l r => some { isSet := true, words := (if (!l || isInfty false lo) && (!r || isInfty true hi) then [w!"closed"] else []) ++
      (if (l || isInfty false lo) && (r || isInfty true hi) then [w!"open"] else []) ++ [w!"interval"] }
  | _ => none

/-- `a` or `an` before the text `t` of a phrase: `an open set`, `a unit`. -/
def withArticle (t : Codes) : Codes :=
  -- (`units`, `prime ideals`: a plural has none)
  if t.getLast? == some 115 && ![w!"ss", w!"us", w!"is"].any (·.isSuffixOf t) then t else
  (if t.head?.any [97, 101, 105, 111, 117].contains && t.take 3 != w!"uni" && t.take 2 != w!"eu" then w!"an " else w!"a ") ++ t

/-- The letter `x` of an object as a finding can write it: none for an object that has only a letter of the grammar (`every open subset of $A$`). -/
def shownLetter (x : Codes) : Codes := if x == w!"ve" || x == w!"\\everyobj" || x.contains 64 then [] else x

/-- Does the text write the letter `v`? A reading gives letters of its own to objects that have none (`the degree of every vertex of $G$`). -/
def isWritten (st : St) (v : Codes) : Bool :=
  !(shownLetter v).isEmpty && (st.wrote.contains ([36] ++ v ++ [36]) || st.standing.contains v || (st.fixed.any (·.2.name == v) && !st.fixedNow.contains v))

/-- The first of the letters `ls` that none of the texts `used` has. -/
def freeLetter (ls used : List Codes) : Codes :=
  (ls.find? fun l => !used.any fun (t : Codes) => t.contains (l.headD 0)).getD (ls.headD [])

/-- A formula for a finding, where it is a short one: letters, numbers, indices, powers, intervals, unions, intersections and differences. -/
def shortText : Nat → MT → Option Codes
  | 0, _ => none
  | f + 1, m =>
    let pair (l : Codes) (a : MT) (op : Codes) (b : MT) (r : Codes) : Option Codes := do some (l ++ (← shortText f a) ++ op ++ (← shortText f b) ++ r)
    match m with
    | .id n => if n.head? == some 64 then none else some n
    | .num k => some ((Nat.toDigits 10 k).map Char.toNat)
    | .sub a b => pair [] a w!"_{" b w!"}"
    | .sup a b => pair [] a w!"^{" b w!"}"
    | .neg a => (shortText f a).map ([45] ++ ·)
    | .add a b => pair [] a [43] b []
    | .minus a b => pair [] a [45] b []
    | .interval a b => pair [91] a [44] b [93]
    | .ival a b l r => pair (if l then [40] else [91]) a [44] b (if r then [41] else [93])
    | .tuple [a, b] => pair [40] a [44] b [41]
    | .app (.id op) [a, b] => if [w!"\\cup", w!"\\cap", w!"\\setminus"].contains op then pair [] a (op ++ [32]) b [] else none
    | .app (.id g) [a] => if g.head? == some 64 then none else (shortText f a).map fun x => g ++ [40] ++ x ++ [41]
    | _ => none

/-- A chain of bounds for a finding, `1\le i<j`. -/
def shortChain (x : MT) (rs : List (Rel × MT)) : Option Codes := rs.foldl (fun acc (r, y) => do
  let s ← acc
  let sign ← match r with
    | .le => some w!"\\le " | .lt => some [60] | .ge => some w!"\\ge " | .gt => some [62] | .ne => some w!"\\ne " | .eq => some [61] | .mem => some w!"\\in "
    | _ => none
  some (s ++ sign ++ (← shortText 8 y))) (shortText 8 x)

/-- The finding about a letter that the text has introduced, and that stands under an operator or in the condition of a set (`place`) like a variable of it: `$j$` in
`\max_{1\le i<j\le n}` after `Let $j\le n$.` The author can mean both, the maximum over `i` and `j`, and the one over `i` alone beside the `j` of the text. `other`: how
the second one is written. -/
def againText (place w other : Codes) : Codes :=
  w!"the text has introduced $" ++ w ++ w!"$, and " ++ place ++ w!" it stands like a new variable: use another letter there" ++
    (if other.isEmpty then [] else w!", or " ++ other ++ w!" if you mean the $" ++ w ++ w!"$ of the text")

/-- The letters of an operator with several of them, each with its range, from the outer one on: at most `n` nested sums or products (`Math.orderedSum`), or the nested sets
of values below a maximum or a supremum (`Math.extrImage`). With what stands below them. -/
def lettersUnder (sums : Bool) : Nat → MT → List (Codes × MT) × MT
  | 0, m => ([], m)
  | n + 1, m => match m with
    | .app (.id _) [d, .mapsto (.id v) b] => if !sums then ([], m) else let (vs, e) := lettersUnder sums n b; ((v, d) :: vs, e)
    | .image b v d => if sums then ([], m) else let (vs, e) := lettersUnder sums n b; ((v, d) :: vs, e)
    | m => ([], m)

/-- What the range of the letter `v` says on its left, and on its right: `1\le` and `<j` of `1\le v<j`. -/
def boundsAround (v : Codes) : MT → Option (MT × Rel × Option (Rel × MT))
  | .setOf _ _ (.chain lo ((r, .id w) :: rest) :: _) => if w == v then some (lo, r, rest.head?) else none
  | .ival lo hi l r => some (lo, if l then .lt else .le, some (if r then .lt else .le, hi))
  | _ => none

/-- Whether a letter means something where a formula is read: a variable of the scope, a symbol of the article, a letter of the text that this reading does not have. Not a
letter that an earlier claim or a definition has bound for itself: `For every $j\le n$, we have $x_j\ge0$.` and `Let $a_i=x_i^2$ for $1\le i\le n$.` in front of
`$\sum_{1\le i<j\le n}a_ia_j\ge0$`. -/
def isTaken (sc : Scope) (v : Codes) : M Bool := do
  if (lookupLocal sc v).isSome || (← lookupGlob v).isSome then return true
  let st ← get
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  let ofDef : Bool := st.ofDefs.any (fun (e, n, _) => here e && n == v) && !st.opened.any fun o => here o.env && o.name == v
  return (st.envBinders.any (·.name == v) && !st.openBinders.any (·.name == v) && !ofDef) || st.textLetters.contains v

/-- An operator binds several letters, `\max_{1\le i<j\le n}`, and one of them has a meaning already: a finding (`againText`). `name`: the word for the operator, `sign`: its command. -/
def notAgain (sc : Scope) (name sign : Codes) (vs : List (Codes × MT)) : M Unit := do
  let taken ← vs.filterM fun (v, _) => isTaken sc v
  let some (w, _) := taken.head? | return
  let alone (v : Codes) (chain : Option Codes) : Codes := match chain with
    | some s => w!"write the bound of $" ++ v ++ w!"$ alone, $" ++ sign ++ w!"_{" ++ s ++ w!"}$,"
    | none => []
  let other : Codes := match vs, taken with
    | [(a, d1), (b, d2)], [_] => match boundsAround a d1, boundsAround b d2 with
      | some (lo, r1, _), some (.id a', r2, upper) =>
        if a' != a then [] else if w == b then alone a (shortChain lo [(r1, .id a), (r2, .id b)]) else alone b (shortChain (.id a) ((r2, .id b) :: upper.toList))
      | _, _ => []
    | _ :: _ :: _ :: _, _ => if taken.length < vs.length then w!"write one " ++ name ++ w!" for each new variable," else []
    | _, _ => []
  fail E.finding (againText (w!"under the " ++ name) w other)

/-- Whether an index says that the letter `v` in it is an integer: `x_v`, `x_{v+1}`, `x_{2v}` and `x_{v,j}` do, `x_{\lfloor nv\rfloor}` does not. -/
def ofIndex (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .id w => w == v
    | .add a b | .minus a b => ofIndex v f a || ofIndex v f b
    | .mul (.num _) b => ofIndex v f b
    | .tuple xs => xs.any (ofIndex v f)
    | _ => false

/-- The first and the last index of a sum, a product or a list with dots: `1` and `l` of `\sum_{i=1}^lx_i`, `x_1+\dots+x_l`, `\{1,\dots,l\}`, `\{x_1,\dots,x_l\}` and of the list
`x_1,\dots,x_l` of a phrase (`@seq`). Not the bound `x` of `\sum_{n\le x}a_n`, which may be any number. -/
def listEnds (m : MT) : List MT :=
  let dots (v : Codes) (d : MT) : List MT := match d with
    | .setOf (.id w) (.id r) [.chain lo [(.le, .id w'), (.le, hi)]] => if w == v && w' == v && r == w!"\\mathbb{Z}" then [lo, hi] else []
    | _ => []
  match m with
  | .bigop _ _ lo hi _ => [lo, hi]
  | .app (.id s) [lo, hi, _] => if s == w!"@seq" then [lo, hi] else []
  | .image _ v d => dots v d
  | .setOf .. => dots Math.intervalVar m
  | _ => []

/-- Whether the letter `v` is an integer by its place in `m`: an index of a list or a sequence of the text, `q` in `|x_p-x_q|` after `Let $x_1,\dots,x_n$ be real numbers.`, not
the time `t` in `X_t`. Of a letter whose name does not say it also the end of a sum or a list, `l` in `\sum_{i=1}^lx_i` (`listEnds`). -/
def atList (st : St) (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m =>
    let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
    (match m with
      | .sub (.id x) i => (st.seqs.any (·.1 == x) || st.infSeqs.any fun (e, n) => n == x && here e) && ofIndex v 8 i
      | _ => !Math.isIndexLetter v && (listEnds m).any (ofIndex v 8)) || (MT.children m).any (atList st v f)

/-- The letters `vs` below the maximum or the supremum `name` of `e` (`lettersUnder`), where the names of some of them do not say that they are integers. A letter that is an
index of a list of the text is one, and so are the others between the same bounds (`Math.orderedValues`): `|x_p-x_q|` below `1\le p<q\le n`. So is `l` beside an index,
`1\le k<l\le n`. About any other letter beside an index nothing says whether it is an integer or a real number, `1\le n<x`: a finding. `defined`: the letters at
the index of a sequence that the article defines (`wholeUnder`). -/
def wholeLetters (name : Codes) (vs : List (Codes × MT)) (e : MT) (defined : List Codes) : M (List (Codes × MT)) := do
  let st ← get
  let listed := (vs.map (·.1)).filter fun v => defined.contains v || atList st v 32 e || vs.any fun (_, d) => atList st v 32 d
  -- (the letters of one chain: the range of `j` in `1\le i<j\le n` begins at `i`, and the one of `i` has no end)
  let follows : Bool := (vs.zip (vs.drop 1)).all fun ((a, _), (b, d)) => match boundsAround b d with
    | some (.id a', _) => a' == a
    | _ => false
  let named (v : Codes) (d : MT) : Bool := match d with
    | .ival .. => !Grammar.isIndexNamed v
    | .setOf (.id w) _ [.chain ..] => w == v && Grammar.isIndexNamed v
    | _ => false
  let endless : Bool := (vs.head?.bind fun (v, d) => boundsAround v d).any fun (_, _, hi) => match hi with
    | some (_, hi) => isInfty true hi
    | none => true
  let ordered : Bool := vs.length > 1 && follows && endless && vs.all fun (v, d) => named v d
  let index := vs.find? fun (v, _) => isIndex st v
  let own : List Codes := if ordered && (!listed.isEmpty || index.isSome) then vs.map (·.1) else listed
  if let (true, some (k, _)) := (listed.isEmpty, index) then
    if let some v := own.find? fun v => !isIndex st v && v != [108] then
      fail E.finding (w!"nothing says whether $" ++ v ++ w!"$ is a real number, or an integer like $" ++ k ++ w!"$: use index letters ($i$, $j$, $k$, $m$, $n$) for integers, or write one " ++
        name ++ w!" for each letter")
  -- (`1\le i<\infty` says no more than `i\ge1`. `\|f\|<\infty` is a condition on `f`)
  let letter (m : MT) : Bool := match m with | .id w => vs.any (·.1 == w) | _ => false
  let finite (c : MT) : List MT := match c with
    | .chain x rs =>
      let above : Bool := (x :: rs.map (·.2)).dropLast.getLast?.any letter && rs.getLast?.any fun (r, y) => r == .lt && isInfty true y
      let rs := if above then rs.dropLast else rs
      match rs with
      | [] => []
      | (r, y) :: rest => if r != .lt || !isInfty false x || !letter y then [.chain x rs] else if rest.isEmpty then [] else [.chain y rest]
    | c => [c]
  return vs.map fun (v, d) => match d with
    | .ival lo hi l r =>
      let above : List (Rel × MT) := if isInfty true hi then [] else [(if r then .lt else .le, hi)]
      let conds : List MT := if !isInfty false lo then [.chain lo ((if l then .lt else .le, .id v) :: above)] else if above.isEmpty then [] else [.chain (.id v) above]
      (v, if own.contains v then .setOf (.id v) (.id w!"\\mathbb{Z}") conds else d)
    -- (`\max_{1\le q\le n,\ x_q>0}x_q`)
    | .setOf (.id w) (.id r) cs => (v, .setOf (.id w) (.id (if w == v && r == w!"\\mathbb{R}" && listed.contains v then w!"\\mathbb{Z}" else r)) (cs.flatMap finite))
    | _ => (v, d)

/-- The parts of a condition, `0<x` and `x<y` of `0<x<y`, each with the terms that it is about: the element of `y\in A`. -/
def conditionLinks (conds : List MT) : List (MT × MT) := conds.flatMap fun c => match c with
  | .chain x rs => ((x :: rs.map (·.2)).zip rs).map fun (a, (r, b)) => (.chain a [(r, b)], if r == .mem || r == .nmem || r == .subset || r == .psubset then a else .chain a [(r, b)])
  | c => [(c, c)]

/-- A part of a condition under an operator with the variables `vs`, or in a set in braces, that names none of them is about something else. If this is a number (or an element of a
type) of the text, and `body` or another part names it too, the author may mean one more variable: `1\le j\le n` in `\substack{1\le i\le n\\ 1\le j\le n}` below `x_{ij}`,
`y<1` in `\{f(x)f(y) : 0<x<y<1\}`. Then this is a finding, and the letter is not read as the one of the text. (`\sum_{1\le i<j}`, `\sup_{x\in A,\ x<y}` and
`\sum_{i\le n,\ m\ge1}x_i` are about the `j`, `y` and `m` of the text.) -/
def notStray (sc : Scope) (place : Codes) (vs : List Codes) (conds body : List MT) : M Unit := do
  let names (m : MT) : List Codes := openNames 32 [] m
  let (mine, others) := (conditionLinks conds).partition fun p => vs.any (nameAmong (names p.1))
  if others.isEmpty || vs.isEmpty then return
  let near := (mine.flatMap fun p => names p.1) ++ body.flatMap names
  -- (`1\le j\le n` with a `j` that means nothing: this is what the reading of the condition says)
  let others ← others.filterM fun p => do
    let unknown ← (names p.1).filterM fun w => do pure (Math.isPlainLetter w && (lookupLocal sc w).isNone && (← lookupGlob w).isNone)
    pure unknown.isEmpty
  let isObject (t : Ty) : Bool := match t with | .fn _ _ | .kind _ | .prop => false | _ => true
  let known (w : Codes) : M Bool := do match lookupLocal sc w with
    | some (_, t) => pure (isObject t)
    | none => match ← lookupGlob w with
      | some (_, g) => pure (isObject g.ty)
      | none => pure false
  let strays ← ((others.flatMap fun p => names p.2).filter near.contains).eraseDups.filterM known
  let some w := strays.head? | return
  -- (the condition without this part, where it is one chain)
  let own (a b : MT) : Bool := vs.any (nameAmong (names a ++ names b))
  let kept : Option Codes := match vs, conds with
    | [_], [.chain x rs] =>
      let links := ((x :: rs.map (·.2)).zip rs).dropWhile fun (a, (_, b)) => !own a b
      let links := links.takeWhile fun (a, (_, b)) => own a b
      (links.head?).bind fun (a, _) => shortChain a (links.map (·.2))
    | _, _ => none
  fail E.finding (againText place w (match vs, kept with
    | [v], some s => w!"write the bound of $" ++ v ++ w!"$ alone, $" ++ s ++ w!"$,"
    | [v], none => w!"write only conditions on $" ++ v ++ w!"$ there"
    | _, _ => w!"leave out the part of the condition that is about $" ++ w ++ w!"$ alone"))

/-- Whether the words that introduce a set say that it is a structure of its own: `subgroup`, not `subset`. -/
def ofSubstructure (words : List Codes) : Bool := words.any fun w => (w!"sub").isPrefixOf w && w != w!"subset" && w != w!"subsets"

/-- Whether the words that introduce a set say no more than that it consists of elements of the structure around it: a subset, an ideal, a basis, or a set that a formula puts there
(`A\subseteq R`). The centre of `G` is a structure of its own. -/
def ofMereSet (words : List Codes) : Bool := !ofSubstructure words && (words.isEmpty ||
  words.any [w!"subset", w!"subsets", w!"ideal", w!"ideals", w!"set", w!"sets", w!"basis", w!"bases"].contains)

/-- Whether the text makes the set `m` in a way that gives no structure of its own: a difference, a complement (without a neutral element), a union, and what a mere subset has in
common with another set. -/
def madeAsSet (st : St) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .id n | .sub (.id n) _ => (originOf st n).any fun o => ofMereSet o.words
    | .app (.id op) [a, b] => op == w!"\\setminus" || op == w!"\\cup" || (op == w!"\\cap" && (madeAsSet st f a || madeAsSet st f b))
    | .sup _ (.id c) => c == w!"c" || c == w!"\\complement"
    | _ => false

/-- The outermost sets into which the text has put the set `s` of elements, `R` for a subset of an ideal of `R` (several, for a set that is made of sets), and the sets on the way
from `s` that are structures of their own, the subrings of `R`. -/
def outermost (st : St) : Nat → MT → List MT × List MT
  | 0, _ => ([], [])
  | f + 1, s =>
    let ofLetter (n : Codes) : List MT × List MT :=
      match originOf st n with
      | none => ([s], [])
      | some o =>
        let own : List MT := if ofSubstructure o.words then [s] else []
        -- (a field extension of `K` does not lie in `K`)
        let lies : Bool := ofSubstructure o.words || ofMereSet o.words
        match o.inside with
        | some m => if !lies || Math.sameTerm 16 m (.id n) then ([s], own) else
          let (r, l) := outermost st f m
          (r, own ++ l)
        | none => ([s], own)
    match s with
    | .id n | .sub (.id n) _ => ofLetter n
    | .app (.id op) [a, b] =>
      if ![w!"\\cup", w!"\\cap", w!"\\setminus"].contains op then ([s], []) else
      let (r, l) := outermost st f a
      let (r', l') := outermost st f b
      (r ++ r', l ++ l')
    | .sup a (.id c) => if c == w!"c" || c == w!"\\complement" then outermost st f a else ([s], [])
    | .setOf _ d _ => outermost st f d
    | _ => ([s], [])

/-- Notions whose value is a set in a larger space: `the closure of $A$`. -/
def setNotions : List Codes := [w!"closure", w!"interior", w!"boundary", w!"frontier", w!"centre", w!"center", w!"kernel", w!"image", w!"ball", w!"sphere"]

/-- Whether the text describes the set `m` as such a set: `Let $F$ be the closure of $A$.` -/
def isDescribed (st : St) (m : MT) : Bool := match m with
  | .id n => (originOf st n).any fun o => o.words.head? == some w!"@the" && !o.words.contains w!"algebraic" && o.words.any setNotions.contains
  | _ => false

/-- Whether the set `m` of elements is a whole structure in the field `structures`, where structures are sets: the text puts it into no other set. -/
def isStructure (st : St) (m : MT) : Bool :=
  let made : Bool := match m with
    | .app (.id op) _ => op == w!"@bigcup" || op == w!"@bigcap" || st.objSigs.any (·.2.1 == op)
    | .app _ _ | .finset _ | .setCond _ _ | .image _ _ _ => true
    | m => isDescribed st m
  !made && (outermost st 8 m).1.any (Math.sameTerm 16 m)

/-- The name of the structure around the set `m` in the field `structures`, for a finding. -/
def structureName (st : St) (m : MT) : Codes :=
  match (outermost st 8 m).1 with
  | r :: rs => if rs.all (Math.sameTerm 16 r) && !Math.sameTerm 16 r m then (shortText 16 r).getD w!"X" else w!"X"
  | [] => w!"X"

/-- What the text has put an object into, other than the whole line or the whole structure. -/
structure Around where
  /-- the set, for a finding: `$\mathbb{N}$`, `the set of positive integers` -/
  text : Codes
  /-- its formula, if a finding can write it -/
  formula : Option Codes := none
  /-- its elements are the vertices of a graph -/
  vertices : Bool := false
  /-- it is closed -/
  closed : Bool := false
  /-- it is open -/
  opened : Bool := false
  /-- it is an interval -/
  interval : Bool := false
  /-- it consists of integers or of rational numbers -/
  scattered : Bool := false
  /-- the words `compact`, `closed` and `open` that the text says of it, but not where it introduces it: `Suppose that $K$ is compact.` -/
  later : List Codes := []
  /-- it is dense in the line -/
  dense : Bool := false
  /-- it is a structure of its own, as a subgroup is -/
  own : Bool := false
  /-- in the field `structures`, where structures are sets: the structure around it -/
  whole : Option Codes := none
  deriving Inhabited

/-- The words of the nouns for the vertices of a graph. -/
def vertexWords : List Codes := [w!"vertex", w!"vertices", w!"leaf", w!"leaves", w!"neighbour", w!"neighbours", w!"neighbor", w!"neighbors"]

/-- Words in front of a noun that only count its objects: `a set of at most two real numbers`. -/
def countingWords : List Codes := [w!"all", w!"distinct", w!"different", w!"at", w!"most", w!"least", w!"exactly", w!"finitely", w!"infinitely", w!"countably", w!"uncountably",
  w!"many", w!"two", w!"three", w!"four", w!"five"]

/-- What `Origin` says about the set around an object of the type `t`. `none`: nothing but the line or the structure. -/
def aroundOf (st : St) (t : Ty) : Nat → Origin → Option Around
  | 0, _ => none
  | f + 1, o =>
    let said (ws l : List Codes) : Bool := ws.any l.contains
    match o.inside with
    | some m =>
      let formula := shortText 16 m
      -- (a structure of the field `structures` is a set, too: `X`, for `A\subseteq X`)
      let ofSets : Bool := !t.bound && ofElements st.vocab t
      if ofSets && isStructure st m then none else
      let a : Around := { text := match formula with | some x => [36] ++ x ++ [36] | none => w!"the set that the text names", formula := formula,
                          whole := if ofSets then some (structureName st m) else none }
      match m with
      | .id n =>
        if n == w!"\\mathbb{R}" then none
        else if (w!"\\mathbb{N}").isPrefixOf n || (w!"\\mathbb{Z}").isPrefixOf n then some { a with closed := true, scattered := true }
        else if (w!"\\mathbb{Q}").isPrefixOf n then some { a with scattered := true, dense := n == w!"\\mathbb{Q}" }
        else if (w!"\\mathbb{R}_").isPrefixOf n && (rayNamed st n).isSome then
          some (if rayNamed st n == some true then { a with opened := true, interval := true } else { a with closed := true, interval := true })
        else match originOf st n with
          | none => some { a with own := t.bound }
          | some o' =>
            let up := aroundOf st t f o'
            let ws := o'.words
            some { a with
              vertices := (t == .real && said ws vertexWords) || up.any (·.vertices)
              closed := said ws [w!"closed"] || (compactIsClosed st t && said ws [w!"compact"]) || up.any fun u => u.scattered && u.closed
              opened := said ws [w!"open"]
              later := [w!"compact", w!"closed", w!"open"].filter fun w => (w != w!"compact" || compactIsClosed st t) && !ws.contains w && o'.said.any (hasWords · w)
              interval := said ws [w!"interval"]
              scattered := up.any (·.scattered)
              own := t.bound && ws.any fun w => (w!"sub").isPrefixOf w && w != w!"subset" && w != w!"subsets" }
      | .interval _ _ => some { a with closed := true, interval := true }
      | .ival lo hi l r => some { a with
          closed := (!l || isInfty false lo) && (!r || isInfty true hi), opened := (l || isInfty false lo) && (r || isInfty true hi), interval := true }
      | .tuple [_, _] => some { a with opened := true, interval := true }
      -- (points of `\mathbb{R}^n`: all of them)
      | .sup (.id r) _ => if t != .real && (r == w!"\\mathbb{R}" || r == w!"\\mathbb{C}") then none else
          some { a with own := t.bound, closed := (w!"\\mathbb{Z}").isPrefixOf r || (w!"\\mathbb{N}").isPrefixOf r }
      | m => some { a with own := t.bound && !madeAsSet st 8 m }
    | none =>
      let vertices := t == .real && said o.words vertexWords
      let named := o.words.head? == some w!"@the"
      let rest := ((o.words.dropWhile fun w => w != w!"set" && w != w!"sets").drop 1)
      let rest := match rest with
        | w :: r => if w == w!"of" then r.dropWhile countingWords.contains else []
        | [] => []
      -- (`a set of measure zero` does not say what its elements are)
      let elements : Bool := rest.any fun w => w.getLast? == some 115
      if vertices then some { text := w!"the vertex set of the graph", vertices := true }
      else if t != .real || !elements || said (rest.take 1) [w!"real", w!"reals", w!"numbers", w!"points", w!"elements"] then none
      else
        let whole := said rest [w!"integer", w!"integers", w!"natural", w!"naturals", w!"prime", w!"primes", w!"even", w!"odd", w!"composite"]
        let signed (l : List Codes) : Bool := said (rest.take 1) l && said rest [w!"real", w!"reals", w!"numbers"] && !said rest [w!"rational", w!"irrational"] && !whole
        -- (`the set of even integers` is this set itself, and lies in the integers)
        if named then (if whole then some { text := w!"$\\mathbb{Z}$", formula := some w!"\\mathbb{Z}", closed := true, scattered := true } else none) else
        -- (`a set of positive real numbers` is one of real numbers: `open` and `closed` are meant in the line)
        let sign := signed [w!"positive", w!"negative", w!"nonnegative", w!"nonpositive"]
        some { text := w!"the set of " ++ (rest.intersperse [32]).flatten
               closed := whole || sign, opened := sign, interval := sign, scattered := whole || said rest [w!"rational", w!"rationals"]
               dense := [w!"rational", w!"rationals", w!"irrational"].contains (rest.headD []) && rest.length ≤ 2 }

/-- The numbers of which a set of the article consists by its definition: `\mathbb{N}` for `$A=\{n\in\mathbb{N}:…\}$`. -/
def numbersOf : Tm → Option Codes
  | .lam .real _ b => go b
  | _ => none
where
  go : Tm → Option Codes
    | .and p q => (go p).orElse fun _ => go q
    | .app (.prim .isNat) (.loc 0) => some w!"\\mathbb{N}"
    | .app (.prim .isInt) (.loc 0) => some w!"\\mathbb{Z}"
    | _ => none

/-- What the text has put the set `k` of objects of the type `t` into (`aroundOf`): a letter of the statement that is read, or a set that the article defines. -/
def aroundLetter (st : St) (t : Ty) (k : Codes) : Option Around :=
  match originOf st k with
  | some o => if o.isSet then aroundOf st t 8 o else none
  | none => if t != .real then none else do
      let i ← (List.range st.globs.length).find? fun i => (st.globs[i]?).any (fun g => g.key == k && g.ty == .fn .real .prop) && visibleIn st i
      let n ← numbersOf (← st.values[i]?)
      some { text := [36] ++ n ++ [36], formula := some n, closed := true, scattered := true }

/-- Words that depend on the open sets of the space around a set: whether they say the same in the set `a` as in the space around it. `none`: other words. -/
def sameTopology (a : Around) (s : Codes) : Option Bool :=
  if [w!"open", w!"interior of"].contains s then some a.opened
  else if [w!"closed", w!"perfect", w!"closure of", w!"set of limit points of", w!"set of accumulation points of", w!"derived set of"].contains s then some a.closed
  else if s == w!"nowhere dense" then some (a.opened || a.interval)
  else if s == w!"dense" then some a.dense
  else if [w!"boundary of", w!"frontier of", w!"clopen", w!"locally closed", w!"meagre", w!"meager"].contains s then some (a.opened && a.closed)
  else if s == w!"complement of" then some false
  else none

/-- What is said of a set by its number of elements alone. -/
def countWords : List Codes := [w!"finite", w!"infinite", w!"nonempty", w!"empty", w!"countable", w!"uncountable", w!"with elements", w!"number of elements of", w!"cardinality of",
  w!"nontrivial", w!"trivial", w!"subsingleton"]

/-- Whether words about a set of real numbers say the same in the set `a` that the text has put it into as in the real line. -/
def sameOnLine (a : Around) (s : Codes) : Bool :=
  if a.vertices then countWords.contains s
  else if s == w!"convex" then !a.scattered
  else (sameTopology a s).getD true

/-- The finding about such words `s` said of `x`: a wording for the meaning in the set `a`, and one for the meaning in the line or in the structure `whole` (a formula). -/
def aroundText (real : Bool) (whole x : Codes) (a : Around) (s : Codes) : Codes :=
  let m (t : Codes) : Codes := [36] ++ t ++ [36]
  let x := shownLetter x
  let compound : Bool := x.contains 32 || x.contains 94
  -- (a letter for the set around, where the text gives it in words, and one for the set itself)
  let base : Codes := a.formula.getD (if a.vertices then w!"V" else freeLetter [w!"B", w!"S", w!"T", w!"E"] [x])
  let given : Codes := if a.formula.isSome then [] else w!" (Let " ++ m base ++ w!" be " ++ (if a.vertices then w!"the vertex set of $G$" else a.text) ++ w!".)"
  let letter : Codes := if x.isEmpty || compound then freeLetter [w!"A", w!"U", w!"K", w!"D"] [base] else x
  let minus (y : Codes) : Codes := m (y ++ w!"\\setminus" ++ (if compound then w!"(" ++ x ++ w!")" else [32] ++ x))
  let places : Codes := a.text ++ w!" or in " ++ (if real then w!"the real line" else m whole)
  if s == w!"complement of" then
    if a.vertices then w!"the complement of " ++ m x ++ w!" would be the one in the real line, and the elements are vertices of a graph: write " ++ minus base ++ given
    else w!"the complement of " ++ m x ++ w!" can be taken in " ++ a.text ++ w!" or in " ++ m whole ++ w!": write " ++ minus base ++ w!" or " ++ minus whole ++ given
  else if a.vertices then
    w!"`" ++ s ++ w!"` is said of sets of real numbers here, and the elements of " ++ (if x.isEmpty then w!"the set" else m x) ++
      w!" are vertices of a graph: state the property with the edges of the graph, or define the word"
  else if s == w!"dense" && real then
    w!"`dense` can be meant in " ++ places ++ w!": write `dense in " ++ m base ++ w!"` or `dense in $\\mathbb{R}$`" ++ given
  else
    let sort (l : Codes) : Codes := if real then w!"set " ++ m l ++ w!" of real numbers" else w!"subset " ++ m l ++ w!" of " ++ m whole
    let inside : Codes := w!" with " ++ m (letter ++ w!"\\subseteq " ++ base)
    -- (`closed` says the same in a closed set as around it, but the text says that it is one in another place than its introduction)
    let same (l : Codes) : Bool := sameTopology { a with closed := a.closed || l != w!"open", opened := a.opened || l == w!"open" } s == some true
    let differ : Codes := w!", and the two can differ: " ++ (match a.formula, a.later.find? same with
      | some y, some l => w!"introduce " ++ m y ++ w!" as " ++ withArticle (l ++ (if real then w!" set of real numbers" else w!" subset of " ++ m whole)) ++
          w!", where they are the same, or "
      | _, _ => [])
    if s.drop (s.length - 3) == w!" of" then
      w!"the " ++ s ++ [32] ++ m x ++ w!" can be taken in " ++ places ++ differ ++ w!"introduce " ++ withArticle (sort letter) ++ inside ++
        w!" for the second; for the first, write the set in a formula" ++ given
    else
      -- (`open` in `S`: `U=S\cap V` with an open set `V`)
      let trace : Codes := if s == w!"open" || s == w!"closed" then
          let v := freeLetter (if s == w!"open" then [w!"V", w!"W", w!"O"] else [w!"C", w!"F", w!"E"]) [letter, base]
          w!" for the second, and " ++ withArticle (sort letter) ++ w!" with " ++ m (letter ++ [61] ++ (if base.contains 32 then w!"(" ++ base ++ w!")" else base) ++ w!"\\cap " ++ v) ++
            w!" for some " ++ s ++ (if real then w!" set " ++ m v else w!" subset " ++ m v ++ w!" of " ++ m whole) ++ w!" for the first"
        else w!" for the second; for the first, state the property in a formula"
      w!"`" ++ s ++ w!"` can be meant in " ++ places ++ differ ++ w!"write " ++ withArticle (s ++ [32] ++ sort letter) ++ inside ++ trace ++ given

/-- The letters of a set that is made of sets by unions, intersections, differences and complements. -/
def setLetters : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with
    | .id n => [n]
    | .sup b (.id _) | .sub b _ => setLetters f b
    | .app (.id op) [a, b] => if [w!"\\cup", w!"\\cap", w!"\\setminus"].contains op then setLetters f a ++ setLetters f b else []
    | _ => []

/-- Whether the text introduces the letter `x` as a set and does not say what its elements are: `Let $X$ be a nonempty set.` -/
def isBareSet (st : St) (x : Codes) : Bool := (originOf st x).any fun o =>
  o.isSet && o.inside.isNone && o.words.getLast? == some w!"set" &&
    o.words.dropLast.all [w!"finite", w!"infinite", w!"nonempty", w!"countable", w!"uncountable", w!"arbitrary", w!"given", w!"fixed"].contains

/-- The set `X` in which the complement of the set `m` of objects of the type `t` is taken, where the text leaves no other: it puts `m`, or each set of which `m` is made, into `X`,
and says of `X` that it is a structure of the field `structures` (a topological space), or a set and not what its elements are. The real line is not in such a text. -/
def complementBase (st : St) (t : Ty) (m : MT) : Option MT := do
  let ins ← match m with
    | .setOf _ d _ => some [d]
    | _ => (setLetters 16 m).mapM fun k => (originOf st k).bind fun o => if o.isSet then o.inside else none
  let x ← ins.head?
  let .id n := x | none
  if !ins.all (Math.sameTerm 16 x) then none
  else if t == .real then (if isBareSet st n then some x else none)
  else if !t.bound && ofElements st.vocab t && isStructure st x then some x else none

/-- `the complement of $m$` as `X\setminus m` (`complementBase`). `val` elaborates a formula. -/
def complementValue (val : MT → M (Tm × Ty)) (m : MT) : M (Option (Tm × Ty)) := do
  let st ← get
  match ← tryCatch (some <$> val m) fun _ => pure none with
  | some (_, .fn t .prop) => match complementBase st t m with
    | some x => some <$> val (.app (.id w!"\\setminus") [x, m])
    | none => do set st; pure none
  | _ => do set st; pure none

/-- The name of a type in a formula: `\mathbb{R}`, `G`. -/
def wholeName (t : Ty) : M Codes := do
  if t == .real then return w!"\\mathbb{R}"
  if !t.bound && ofElements (← get).vocab t then return w!"X"
  let n ← tyName t
  let n := if n.head? == some 36 && n.getLast? == some 36 then (n.drop 1).dropLast else w!"X"
  pure (if n == w!"\\mathrm{Vec}" then w!"\\mathbb{R}^n" else n)

/-- Notions of the subsets of a structure that are taken in the structure, of a set in a part of it. -/
def structureNotions : List Codes := [w!"normalizer of", w!"centralizer of", w!"additive centralizer of", w!"commutant of", w!"commensurator of", w!"normal closure of", w!"normal core of", w!"annihilator of"]

/-- The type of the argument `i` of a notion of the type `t`. -/
def argType : Nat → Ty → Option Ty
  | 0, .fn a _ => some a
  | i + 1, .fn _ b => argType i b
  | _, _ => none

/-- Whether the value of a notion does not look at its argument `i`: `the exponent of $G$` is that of the group whose elements are those of `G`. Not for
a numeral: `the identity element of $H$` is that of the group around `H`. -/
def ignoresArg : Nat → Tm → Bool
  | 0, .lam _ d b => d == .tt && !(match b with | .num _ | .numAt _ _ => true | _ => false) && Tm.subst (.num 0) 0 b == Tm.subst (.num 1) 0 b
  | i + 1, .lam _ _ b => ignoresArg i b
  | _, _ => false

/-- The finding about words that the vocabulary has for a whole structure only, said of a part `x` of one. -/
def wholeOnlyText (words x : Codes) : Codes :=
  w!"`" ++ words ++ w!"` is read of a whole structure only, and " ++ x ++ w!" is a part of one: introduce " ++ x ++ w!" as a structure of its own, or state the property in formulas"

/-- A notion of the vocabulary (`the closure of $A$`, `the complement of $A$`) at a set that the text has put into another one, where the notion is not the same there
and in the whole line or structure; and a notion of a whole structure (`the least element of $P$`) at a part of it: a finding. -/
def insideArgs (p : Phrase) (args : List (MT × Tm × Ty)) : M Unit := do
  let st ← get
  let s := saidWords p
  for ((m, a, ty), i) in args.zip (List.range args.length) do
    let part : Bool := match a, ty with
      | .lam _ .tt .tt, _ => false
      | _, .fn t .prop => t.bound
      | _, _ => false
    if part && st.vocab.notions.any (fun n => n.name == p && argType i n.ty == some ty && ignoresArg i n.value) then
      let words := if [w!" of", w!" on", w!" in"].contains (s.drop (s.length - 3)) then s.take (s.length - 3) else s
      fail E.stop (wholeOnlyText words (match shortText 16 m with | some x => [36] ++ x ++ [36] | none => w!"the set behind it"))
  for (m, _, ty) in args do
    match ty with
    | .fn t .prop =>
      -- (every letter of the set is a set in a part, `$A\cup B$` with `$A,B\subseteq\mathbb{N}$`)
      let parts := (setLetters 16 m).map (aroundLetter st t)
      let some a := (if parts.any (·.isNone) then none else parts.head?.bind fun x => x) | continue
      -- (`the neighbourhood of $S$ in $G$`: words about the graph)
      if a.vertices && args.any (fun x => x.2.2 != .real && x.2.2 != .fn .real .prop) then continue
      let same : Bool := if t == .real then sameOnLine a s else (sameTopology a s).getD (!(a.own && structureNotions.contains s))
      let unnamed : Codes := match m with
        | .id x => if isWritten st x then [] else w!" ($" ++ x ++ w!"$ stands for the set, which has no letter in the text)"
        | _ => []
      -- (`Let $X$ be a set, let $Y\subseteq X$ and let $A\subseteq Y$.`: the complement in `Y`, or in `X`)
      let outer : Option Codes := match (if t == .real then (outermost st 8 m).1 else []) with
        | .id x :: rest => if rest.all (Math.sameTerm 16 (.id x)) && isBareSet st x then some x else none
        | _ => none
      if !same then fail E.stop (aroundText (t == .real) ((a.whole.orElse fun _ => outer).getD (← wholeName t)) ((shortText 16 m).getD w!"A") a s ++ unnamed)
    | _ => pure ()

/-- The words of a phrase say where they are meant: `on $[a,b]$`, `at $c$`, `from $a$ to infinity`, `of the first $n$ terms`. -/
def saysWhere (p : Phrase) : Bool :=
  (phraseWords p).any [w!"on", w!"at", w!"from", w!"near", w!"to", w!"first", w!"term", w!"terms"].contains

/-- Whether a condition on the point `loc 0` consists of strict bounds (`x>0`, `0<x<1`, `x\ne0`): with a point it holds for all points near it. -/
def isOpenCond (p : Tm) : Bool :=
  let free (t : Tm) : Bool := Tm.subst (.num 0) 0 t == Tm.subst (.num 1) 0 t
  (Tm.conjuncts p).all fun c => match c with
    | .lt a b | .not (.eq a b) => (a == .loc 0 && free b) || (b == .loc 0 && free a)
    | _ => false

/-- Words of the vocabulary about a function at a point (`the elasticity of $f$ at $x$`) that need the values near the point alone: they are read of a
function on an open set. Other words with `at` (`the difference quotient of $f$ at $x$ with step $h$`) use the values elsewhere too. -/
def nearPoint (p : Phrase) : Bool :=
  let ws := phraseWords p
  let first := [w!"elasticity", w!"price", w!"marginal", w!"average", w!"condition", w!"Taylor", w!"taylor", w!"curvature", w!"radius", w!"Wronskian",
    w!"wronskian", w!"descent"]
  (ws.head?.any first.contains) && ws.contains w!"at" && !ws.contains w!"on" && !ws.contains w!"from"

/-- Where the real functions among the arguments `args` of a phrase of the vocabulary are defined, if that is less than the line: what the
domains say of their point `loc 0`. -/
def smallerArgs (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (args : List (MT × Ty)) : M (List Tm) := do
  let st0 ← get
  let mut ds : List Tm := []
  for (m, ty) in args do
    if ty == .fn .real .real then ds := ds ++ (← fnDomains mem ((w!"@t", .real) :: sc) .real 4096 [m] [])
  set st0
  pure (ds.filter isSmaller).eraseDups

/-- Whether a term says of its local `k` that it is an integer or a natural number. -/
def saysInteger : Nat → Tm → Bool
  | k, .app (.prim .isNat) x | k, .app (.prim .isInt) x => x == .loc k || saysInteger k x
  | k, .app f x | k, .and f x | k, .or f x | k, .imp f x | k, .iff f x | k, .guard f x | k, .add f x | k, .sub f x | k, .mul f x | k, .div f x
  | k, .eq f x | k, .lt f x | k, .le f x => saysInteger k f || saysInteger k x
  | k, .lam _ d b => saysInteger (k + 1) d || saysInteger (k + 1) b
  | k, .cases c v r => saysInteger k c || saysInteger k v || saysInteger k r
  | k, .neg x | k, .abs x | k, .powNat x _ | k, .not x => saysInteger k x
  | k, .all _ x | k, .ex _ x | k, .the _ x => saysInteger (k + 1) x
  | _, _ => false

/-- The functions whose values at its local `k` a term has: `f` of `f(k)/2`. -/
def functionsAt : Nat → Tm → List Tm
  | k, .app f x => (if x == .loc k then [f] else functionsAt k x) ++ functionsAt k f
  | k, .guard f x | k, .add f x | k, .sub f x | k, .mul f x | k, .div f x => functionsAt k f ++ functionsAt k x
  | k, .cases c v r => functionsAt k c ++ functionsAt k v ++ functionsAt k r
  | k, .neg x | k, .abs x | k, .powNat x _ => functionsAt k x
  | _, _ => []

/-- The value of `t`, a definition of the article at some of its first arguments (`f_n`, `\mathrm{Geo}(p)`), by the definition. -/
def valueAt (st : St) : Nat → Tm → Tm
  | 0, t => t
  | f + 1, t => match t with
    | .glob i => (st.values[i]?).getD t
    | .guard _ e => valueAt st f e
    | .app g a => match valueAt st f g with
      | .lam _ _ b => Tm.subst a 0 b
      | g => .app g a
    | _ => t

/-- Whether a term applies its local `f` to its local `k`. -/
def appliesAt : Nat → Nat → Tm → Bool
  | f, k, .app g x => (g == .loc f && x == .loc k) || appliesAt f k g || appliesAt f k x
  | f, k, .and a b | f, k, .or a b | f, k, .imp a b | f, k, .iff a b | f, k, .guard a b | f, k, .add a b | f, k, .sub a b | f, k, .mul a b
  | f, k, .div a b | f, k, .eq a b | f, k, .lt a b | f, k, .le a b => appliesAt f k a || appliesAt f k b
  | f, k, .lam _ d b => appliesAt (f + 1) (k + 1) d || appliesAt (f + 1) (k + 1) b
  | f, k, .cases c v r => appliesAt f k c || appliesAt f k v || appliesAt f k r
  | f, k, .neg x | f, k, .abs x | f, k, .powNat x _ | f, k, .not x => appliesAt f k x
  | f, k, .all _ x | f, k, .ex _ x | f, k, .the _ x => appliesAt (f + 1) (k + 1) x
  | _, _, _ => false

/-- Whether a statement about its local `f`, a function, says that the arguments of the function are integers (`k\in\mathbb{N}\Rightarrow0\le f(k)`),
itself or by a notion of the article. -/
def onIntegers (st : St) : Nat → Nat → Tm → Bool
  | 0, _, _ => false
  | n + 1, f, t => match t with
    | .all _ b | .ex _ b | .the _ b => (appliesAt (f + 1) 0 b && saysInteger 0 b) || onIntegers st n (f + 1) b
    | .lam _ d b => ((appliesAt (f + 1) 0 d || appliesAt (f + 1) 0 b) && (saysInteger 0 d || saysInteger 0 b)) || onIntegers st n (f + 1) d ||
      onIntegers st n (f + 1) b
    | .app g x => (x == .loc f && (match valueAt st 64 g with | .lam _ _ b => onIntegers st n 0 b | _ => false)) || onIntegers st n f g ||
      onIntegers st n f x
    | .and a b | .or a b | .imp a b | .iff a b | .guard a b | .add a b | .sub a b | .mul a b | .div a b | .eq a b | .lt a b | .le a b =>
      onIntegers st n f a || onIntegers st n f b
    | .cases c v r => onIntegers st n f c || onIntegers st n f v || onIntegers st n f r
    | .neg x | .abs x | .powNat x _ | .not x => onIntegers st n f x
    | _ => false

/-- The same for a predicate of functions. -/
def lawOnNaturals (st : St) : Tm → Bool
  | .lam _ _ b => onIntegers st 4096 0 b
  | _ => false

/-- Whether the text gives the real function `t` on the natural numbers: a letter of which its noun phrase says so (`St.laws`) or that it introduces
as a sequence, a function whose domain or whose value says of its argument that it is an integer, or a function written with the values of such. -/
def givenOnNaturals (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) : Nat → Tm → M Bool
  | 0, _ => pure false
  | f + 1, t => do
    let st ← get
    let rec head : Tm → Tm
      | .app f _ => head f
      | .guard _ e => head e
      | t => t
    match head t with
    | .loc i =>
      let some (n, _) := sc[i]? | return false
      if n.isEmpty then return false
      if (st.laws ++ st.infSeqs).any fun (e, k) => k == n && (e == st.curEnv || st.curProved == some e) then return true
      let ds ← tryCatch (fnDomains mem ((w!"@t", .real) :: sc) .real 4096 [.id n] []) fun _ => pure []
      set st
      pure (ds.any (saysInteger 0))
    | _ =>
      let domain : List (Option Tm) := match restDoms st 64 t with | some (_, ds) => ds.take 1 | none => []
      if domain.any (·.any fun p => match p with | .lam _ _ b => saysInteger 0 b | p => saysInteger 0 p) then return true
      match valueAt st 64 t with
      | .lam _ d b =>
        if saysInteger 0 d || saysInteger 0 b then return true
        (functionsAt 0 b).eraseDups.anyM fun g => givenOnNaturals mem sc f (Tm.subst (.num 0) 0 g)
      | _ => pure false

/-- Words that say themselves which kind of function they are about, or that are said of both. -/
def ofEither (words : List Codes) : Bool := match words with
  | w :: _ => [w!"symmetric", w!"supported", w!"probability", w!"causal", w!"of"].contains w
  | [] => false

/-- A phrase of the vocabulary as a finding prints it, with `…` for a formula between its words. -/
def shownPhrase (p : Phrase) : Codes :=
  let ws := p.map fun i => match i with | .w w => w | _ => w!"…"
  shownWords (ws.reverse.dropWhile (· == w!"…")).reverse

/-- A phrase of the vocabulary with its arguments, `degree of $v$`; with `…` for one that is no short formula. -/
def phraseAt : Phrase → List MT → Codes
  | p, ms =>
    let rec go : Phrase → List MT → List Codes
      | [], _ => []
      | .w w :: p, ms => w :: go p ms
      | .v :: p, m :: ms => ((shortText 16 m).elim w!"…" fun t => [36] ++ t ++ [36]) :: go p ms
      | _ :: p, ms => w!"…" :: go p ms
    ((go p ms).intersperse [32]).flatten

/-- The finding about words `p` that the vocabulary has of numbers and, with the graph, of vertices (`the degree of $v$`), at the vertex `v` of a graph. `g`: the
graph that the text names with it, and whether nothing says at this place what the graph is; otherwise, other graphs are in force in which the words can be meant too. -/
def ofVertexText (st : St) (p : Phrase) (args : List MT) (v : Codes) (g : Option (Codes × Bool)) : Codes :=
  let written := isWritten st v
  let words := phraseAt p (args.map fun m => match m with | .id y => if y == v && !written then .id w!"v" else m | m => m)
  let graph := (g.map (·.1)).getD w!"G"
  let whole := w!"the " ++ words ++ w!" in $" ++ graph ++ w!"$"
  if let some (g, true) := g then
    w!"`the " ++ words ++ w!"` is the one in the graph $" ++ g ++ w!"$, and nothing says here what $" ++ g ++
      w!"$ is: name the graph in the symbol that the sentence defines (For a vertex $v$ of a graph $G$, let $d_G(v)$ denote the degree of $v$.)" else
  let place := match g with
    | some (g, _) => w!" can be meant in $" ++ g ++ w!"$ or in another graph of the text: "
    | none => w!" without its graph is read of numbers: "
  -- (`the order of $v$`: the vocabulary has no such word of a vertex)
  if saidWords p == w!"order of" then
    w!"`the " ++ words ++ w!"` is read of numbers and of elements of a group, and $" ++ (if written then v else w!"v") ++
      w!"$ is a vertex of a graph: write `the degree of $" ++ (if written then v else w!"v") ++ w!"$ in $" ++ graph ++ w!"$` for the number of its neighbours" else
  if written then w!"$" ++ v ++ w!"$ is a vertex of a graph, and `the " ++ words ++ w!"`" ++ place ++ w!"name the graph (" ++ whole ++ w!")"
  else w!"`the " ++ words ++ w!"` of a vertex $v$" ++ place ++ w!"write it with a letter for the vertex and with the graph (for every vertex $v$ of $" ++ graph ++
    w!"$, " ++ whole ++ w!")"

/-- Words that the vocabulary has of numbers and, with the graph, of vertices (`the degree of $v$`), at vertices of a graph: they are meant in the graph that the text
names with the vertices (`a vertex $v$ of $G$`), if no other graph is in force. Otherwise they are a finding, and so is the degree of a number. `none`: the words are
not said of such arguments. -/
def ofVertices (val : MT → M (Tm × Ty)) (sc : Scope) (p : Phrase) (args : List (MT × Tm × Ty)) : M (Option (Tm × Ty)) := do
  let st ← get
  let n? := st.vocab.notions.find? (·.name == p ++ [.w w!"in", .v])
  let s := saidWords p
  if !(n?.isSome || [w!"degree of", w!"order of"].contains s) || args.any (·.2.2 != .real) then return none
  let letters := args.map fun a => match a.1 with | .id v => some v | _ => none
  let vertex (v : Codes) : Option Origin := (originOf st v).bind fun o => if !o.isSet && o.words.any vertexWords.contains then some o else none
  let inForce := sc ++ ((st.envBinders ++ (st.fixed.map (·.2)).filter fun b => st.textLetters.contains b.name).map fun b => (b.name, b.ty))
  let ms := args.map (·.1)
  let some v := (letters.filterMap id).find? fun v => (vertex v).isSome
    | if let (v :: _, true) := (letters.filterMap id, s == w!"degree of") then
        fail E.stop (w!"$" ++ v ++ w!"$ is a number, and a number has no degree: name the graph of a vertex (the degree of $v$ in $G$), or introduce the letter (Let $p$ be a polynomial.)")
      -- (`the distance between $1$ and $3$` in a text about a graph `G`: of the numbers, or of the vertices with these names)
      if let some t := n?.bind fun n => argType args.length n.ty then
        if let some (g, _) := inForce.find? fun (x, u) => u == t && isWritten st x then
          fail E.stop (w!"`the " ++ phraseAt p ms ++ w!"` can be meant of numbers or of vertices of $" ++ g ++ w!"$: write it in a formula ($|x-y|$), or name the graph (the " ++
            phraseAt p ms ++ w!" in $" ++ g ++ w!"$)")
      return none
  if let (some n, some g :: gs) := (n?, letters.map fun x => (x.bind vertex).bind (·.graph)) then
    if let some k := symKey g then
      if gs.all fun x => x.bind symKey == some k then
        -- (a letter that nothing introduces is a number)
        let some (a, t) := (← tryCatch (some <$> val g) fun _ => pure none).filter (·.2 != .real) | do set st; fail E.stop (ofVertexText st p ms v (some (k, true)))
        if argType args.length n.ty == some t then
          if inForce.any fun (x, u) => u == t && x != k && !x.isEmpty then fail E.stop (ofVertexText st p ms v (some (k, false)))
          return some (← applyAll n.value n.ty n.doms (args.map (·.2) ++ [(a, t)]))
  fail E.stop (ofVertexText st p ms v none)

/-- `the distance between $x$ and $y$` of two numbers, in a text that introduces a metric `d` on the real line: a finding. -/
def otherMetric (p : Phrase) (args : List (MT × Tm × Ty)) : M Unit := do
  if ![w!"distance between and", w!"distance from to"].contains (saidWords p) || args.any (·.2.2 != .real) then return
  let st ← get
  let some n := st.vocab.nouns.find? fun n => saidWords n.sing == w!"pseudometric" | return
  let says (q : Tm) : List Tm := conjunctsOf 64 (betaDeep 64 (atLetter q))
  if let some b := (st.envBinders ++ st.fixed.map (·.2)).find? fun b => b.ty == n.ty && b.pred.any fun q => (says n.pred).all (says q).contains then
    fail E.stop (w!"`the " ++ phraseAt p (args.map (·.1)) ++ w!"` can be meant for the metric $" ++ b.name ++ w!"$ or as $|x-y|$: write it in a formula ($" ++ b.name ++ w!"(x,y)$, $|x-y|$)")

/-- `the mean of $f$`, `the entropy of $f$`: words about a probability distribution on `ℕ₀`, of a function of which the text does not say that it is one. -/
def ofLawsText (p : Phrase) : Codes :=
  w!"`" ++ shownPhrase p ++ w!"` is a sum over the natural numbers here, for a probability distribution on $\\mathbb{N}_0$, and the text does not say that this function is one. " ++
    match phraseWords p with
    | [a, _] =>
      if a == w!"mean" then w!"For a density on the whole line write `the mean of the density $f$`, for one on a part of it the integral ($\\int_0^\\infty xf(x)\\,dx$)"
      else if a == w!"entropy" then entropy else formula
    | [a, b, _] =>
      if a == w!"shannon" && b == w!"entropy" then entropy else formula
    | a :: b :: _ =>
      if a == w!"total" && b == w!"variation" then w!"For densities write the integral ($\\frac12\\int_{-\\infty}^\\infty|f(x)-g(x)|\\,dx$)" else formula
    | _ => formula
where
  entropy : Codes := w!"For a density on the whole line write `the differential entropy of $f$`, for one on a part of it the integral"
  formula : Codes := w!"For densities state it in a formula"

/-- `with mean $\mu$`, `the variance of $p$`, `unimodal`: words about a density, of a probability distribution on the natural numbers. -/
def ofDensitiesText (p : Phrase) : Codes :=
  let ws := phraseWords p
  let given := w!", and this function is given on the natural numbers. "
  w!"`" ++ shownPhrase p ++
    if ws.contains w!"unimodal" then w!"` compares the values of a density at all real arguments here" ++ given ++
      w!"State it in a formula ($p(k)\\le p(k+1)$ for $k<m$ and $p(k+1)\\le p(k)$ for $k\\ge m$)"
    else if ws.contains w!"concave" then w!"` compares the values of a density at all real arguments here" ++ given ++
      w!"State it in a formula ($p(k-1)p(k+1)\\le p(k)^2$ for $k\\ge1$)"
    else w!"` is an integral here, for a density" ++ given ++
      (if ws.contains w!"finite" && ws.contains w!"mean" then w!"State it with the series (Suppose that $\\sum_{k=0}^\\infty kp(k)$ converges.)"
      else if ws.contains w!"finite" && ws.contains w!"variance" then w!"State it with the series (Suppose that $\\sum_{k=0}^\\infty k^2p(k)$ converges.)"
      else if ws.contains w!"mean" then w!"Write `the mean of the distribution $p$`, or state it in a formula"
      else if ws.contains w!"variance" then w!"Write `the variance of the distribution $p$`, or state it in a formula"
      else w!"State it in a formula")

/-- Words of the vocabulary about distributions, with the functions `fs` of which they are said: sums over `ℕ₀` of a function that the text gives there,
integrals of any other. The other combinations are findings. -/
def rightKind (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (field : Codes) (p : Phrase) (fs : List (Tm × Ty)) : M Unit := do
  let sums : Bool := [w!"distributions", w!"information"].contains field
  let integrals : Bool := [w!"densities", w!"risk", w!"stochasticorders", w!"transforms"].contains field
  if !(sums || integrals) || ofEither (phraseWords p) then return
  for (t, ty) in fs do
    if ty == .fn .real .real then
      let onN ← givenOnNaturals mem sc 16 t
      if sums && !onN then fail E.stop (ofLawsText p)
      if integrals && onN then fail E.stop (ofDensitiesText p)

/-- Whether a condition on the point `loc 0` holds for all large numbers (`below`: for all small ones), whatever the letters in it are: `x>0`, `x\ne0`, `x\ge a`. -/
def holdsFar (below : Bool) : Tm → Bool
  | .tt => true
  | .and p q => holdsFar below p && holdsFar below q
  | .or p q => holdsFar below p || holdsFar below q
  | .lt a b | .le a b => if below then a == .loc 0 && free b else b == .loc 0 && free a
  | .not (.eq a b) => (a == .loc 0 && free b) || (b == .loc 0 && free a)
  | _ => false
where
  free (t : Tm) : Bool := Tm.subst (.num 0) 0 t == Tm.subst (.num 1) 0 t

/-- `the limit of $f$ at infinity` (`at minus infinity`: `true`): words that need the values at all large (small) numbers alone. -/
def limitFar (p : Phrase) : Option Bool :=
  let ws := phraseWords p
  if ws == [w!"limit", w!"of", w!"at", w!"infinity"] then some false
  else if ws == [w!"limit", w!"of", w!"at", w!"minus", w!"infinity"] then some true else none

/-- Words of the vocabulary about a function on the whole line (`a minimizer of $f$`, `the supremum norm of $f$`), at a function that the text
defines on a smaller set only: a finding. -/
def wholeLineArgs (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (p : Phrase) (args : List (MT × Ty)) : M Unit := do
  let ws := phraseWords p
  -- (`at $x$`: a word about the point, of a function on an open set)
  let atPoint : Bool := ws.contains w!"at" && !(ws.any [w!"on", w!"from", w!"near", w!"to", w!"first", w!"term", w!"terms"].contains)
  if saysWhere p && !atPoint then return
  let ds ← smallerArgs mem sc args
  if ds.isEmpty || (atPoint && nearPoint p && ds.all isOpenCond) || (limitFar p).any (fun below => ds.all fun d => holdsFar below (betaDeep 64 d)) then return
  fail E.stop (wholeLineText [shownPhrase p])

/-- Whether a condition on the function `loc k` says in which set its values lie, other than an interval: `$f\colon\mathbb{N}\to\mathbb{Z}$`, `a sequence of integers`,
`$f\colon\mathbb{N}\to\{0,1\}$`. -/
def valuesInSet : Nat → Tm → Bool
  | k, .and p q => valuesInSet k p || valuesInSet k q
  | k, .all _ p => valuesInSet (k + 1) p
  | k, .imp _ p => valuesInSet k p
  | k, .app _ (.app (.loc i) _) | k, .or (.eq (.app (.loc i) _) _) _ => i == k
  | _, _ => false

/-- Whether the text gives the number `t` as a real one, of which nothing says that it is an integer: a letter that it introduces as a real number
(`realByText`), a value of a function of whose values it says no more than bounds, a fraction, `\pi`, and a sum, a difference or a product with such a number. -/
def realTerm (st : St) (sc : Scope) : Tm → Bool
  | .loc i => (sc[i]?).any fun (n, t) => t == .real && realByText st n
  | .app (.loc i) _ => (sc[i]?).any fun (n, t) => t == .fn .real .real &&
      ((st.newBinders.reverse.find? (·.name == n)).orElse fun _ => st.envBinders.find? (·.name == n)).any fun b => match b.pred with
        | some (.lam _ _ p) => !valuesInSet 0 (betaDeep 64 p)
        | _ => true
  | .div _ _ => true
  | .add a b | .sub a b | .mul a b => realTerm st sc a || realTerm st sc b
  | .neg a | .abs a | .powNat a _ | .guard _ a => realTerm st sc a
  | t => visiblyNoInteger t

/-- `the quotient of $a$ by $b$` is the integer quotient of the field `numbers`: of two numbers that the text gives as integers. Of real numbers it is their
fraction for the reader: a finding. -/
def integerQuotient (sc : Scope) (n : Notion) (args : List (MT × Tm × Ty)) : M Unit := do
  if n.field != w!"numbers" || phraseWords n.name != [w!"quotient", w!"of", w!"by"] then return
  let st ← get
  if args.any fun (_, t, ty) => ty == .real && realTerm st sc t then
    fail E.stop (w!"`the quotient of $a$ by $b$` is the integer quotient $\\lfloor\\frac ab\\rfloor$ here, and the text does not say that both numbers are integers: " ++
      w!"write $\\frac ab$, or introduce them as integers")

/-- `x` lies in the set `a`, and every member of the set is `x`. -/
def onlyMember (t : Ty) (a x : Tm) : Tm :=
  let holds (a x : Tm) : Tm := betaDeep 8 (.app a x)
  .and (holds a x) (.all t (.imp (holds (shift 1 0 a) (.loc 0)) (.eq (.loc 0) (shift 1 0 x))))

/-- The set of which a notion with its arguments names the only member (`the unique member of $A$`), and the type of its members. The value that the vocabulary has for
these words is an arbitrary element where the set has not exactly one member. So an object of which the text says them has the condition `onlyMember`, and inside a formula
they have a value where there is one such member. -/
def setOfOnly (n : Notion) (args : List (Tm × Ty)) : Option (Tm × Ty) :=
  if phraseWords n.name != [w!"unique", w!"member", w!"of"] then none else match args with
    | [(a, .fn t .prop)] => some (a, t)
    | _ => none

/-- `$x$ is the unique member of $A$`, `the unique member of $A$ equals $x$`: an equation with the value that `valueOnDomain` gives these words says that `x` lies in `A` and
that every member of `A` is equal to it. -/
def isOnlyMember (x y : Tm × Ty) : Option Tm :=
  let one (x y : Tm × Ty) : Option Tm := match y.1 with
    | .guard (.ex t p) (.app _ a) => if x.2 == t && p == onlyMember t (shift 1 0 a) (.loc 0) then some (onlyMember t a x.1) else none
    | _ => none
  (one x y).orElse fun _ => one y x

/-- Whether the signature that the text gives the function `f` has a codomain smaller than the line, `f\colon\mathbb{R}\to(0,\infty)`. -/
def smallerCodomain (sc : Scope) (f : MT) : M Bool := do
  let st ← get
  let .id k := f | return false
  let line (c : MT) : Bool := match c with | .id s => s == w!"\\mathbb{R}" | _ => false
  if (lookupLocal sc k).isSome then return st.sigDoms.any fun (e, h, _, c) => h == k && (e == st.curEnv || st.curProved == some e) && !line c
  match ← lookupGlob k with
  | some (i, _) => return st.codomains.any (·.1 == i)
  | none => return false

/-- The value that words of the vocabulary give a function that the text defines on a smaller set than the line: the image, the zeros and the fixed
points of the function are those on its set, and other words are refused (`wholeLineArgs`). And the value of words about vertices in the graph that the text names
(`ofVertices`). `none`: the function is one on the line. -/
def valueOnDomain (mem : Scope → Tm × Ty → MT → M Tm) (val : MT → M (Tm × Ty)) (sc : Scope) (n : Notion) (args : List (MT × Tm × Ty)) : M (Option (Tm × Ty)) := do
  let p := n.name
  if let some v ← ofVertices val sc p args then return some v
  otherMetric p args
  if saidWords p == w!"complement of" then
    if let [(m, _, _)] := args then if let some v ← complementValue val m then return some v
  insideArgs p args
  rightKind mem sc n.field p (args.map (·.2))
  integerQuotient sc n args
  if let some (a, t) := setOfOnly n (args.map (·.2)) then
    let (v, ty) ← applyAll n.value n.ty n.doms (args.map (·.2))
    return some (.guard (.ex t (onlyMember t (shift 1 0 a) (.loc 0))) v, ty)
  if saysWhere p then
    wholeLineArgs mem sc p (args.map fun (m, _, t) => (m, t))
    return none
  let ds ← smallerArgs mem sc (args.map fun (m, _, t) => (m, t))
  -- (a sum over `ℕ₀` of a function that the text defines there)
  let low (d : Tm) : Tm := match d with | .app (.lam _ .tt b) (.loc 0) => Tm.subst (.loc 0) 0 b | d => d
  let ds := if [w!"distributions", w!"information"].contains n.field then ds.filter fun d => low d != .app (.prim .isNat) (.loc 0) else ds
  if ds.isEmpty then
    if n.field == w!"realfunctions" && phraseWords p == [w!"inverse", w!"of"] then
      if ← args.anyM fun (m, _, _) => smallerCodomain sc m then fail E.stop (ontoLineText (phraseWords p))
    return none
  let d := conjAll ds
  let words := (phraseWords p).map fun w => w
  let set (b : Tm) : M (Option (Tm × Ty)) := pure (some (.lam .real .tt b, .fn .real .prop))
  match args with
  | [(_, v, _)] =>
    if words == [w!"image", w!"of"] || words == [w!"range", w!"of"] then
      set (.ex .real (.and (shift 1 1 d) (.eq (.app (shift 2 0 v) (.loc 0)) (.loc 1))))
    else if words == [w!"set", w!"of", w!"zeros", w!"of"] then set (.and d (.eq (.app (shift 1 0 v) (.loc 0)) (.num 0)))
    else if words == [w!"set", w!"of", w!"fixed", w!"points", w!"of"] then set (.and d (.eq (.app (shift 1 0 v) (.loc 0)) (.loc 0)))
    else fail E.stop (wholeLineText words)
  | _ => fail E.stop (wholeLineText words)

/-- A notation of the article for such words, at the same functions. -/
def wholeNotation (mem : Scope → Tm × Ty → MT → M Tm) (valueOf : MT → M (Tm × Ty)) (sc : Scope) (n : Codes) (args : List MT) : M Unit := do
  let some (field, p) := (← get).wholeNotions.lookup n | return
  let xs := match args with
    | [.tuple xs] => xs
    | [.interval a b] => [a, b]
    | xs => xs
  let st0 ← get
  let ts ← xs.mapM fun x => tryCatch (valueOf x) fun _ => pure (Tm.tt, Ty.real)
  set st0
  rightKind mem sc field p ts
  if saysWhere p then return
  if !(← smallerArgs mem sc (xs.zip (ts.map (·.2)))).isEmpty then fail E.stop (wholeLineText (phraseWords p))

/-- An equation `f=g` of two functions (`r` is `=`, `\ne` or `\equiv`): their values are equal at every point of the set on which the text
defines them, with a signature (`f,g\colon D\to\mathbb{R}`) or by a definition. With a number, `f=0`, `f\equiv c`: every value is the number.
`none`: it is no such equation, or one of functions on the whole type, which are equal as objects. -/
def fnEquation (mem : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (r : Rel) (x : MT) (p : Tm × Ty) (y : MT) (q : Tm × Ty) : M (Option Tm) := do
  if !(r == .eq || r == .ne || r == .equiv) then return none
  let isFn (t : Ty) : Bool := match t with
    | .fn _ (.fn _ _) | .fn _ .prop => false
    | .fn _ _ => true
    | _ => false
  -- (a function of real numbers, or on an interval type of the vocabulary; `$f\equiv0$` also for one on a type)
  let numeric (t : Ty) : M Bool := match t with
    | .fn a .real => do pure (a == .real || (r == .equiv && isBase a) || (← intervalOf a).isSome)
    | _ => pure false
  let (x, p, y, q) ← if p.2 == .real && r != .equiv && (← numeric q.2) then pure (y, q, x, p) else pure (x, p, y, q)
  let number : Bool ← if q.2 == .real then numeric p.2 else pure false
  if !(isFn p.2 && (p.2 == q.2 || number)) then return none
  let .fn a c := p.2 | return none
  if number then
    -- (`$f=f(x)$`, `$f=x^2$` name the function by its value: no equation with a number)
    if r != .equiv && shift 1 0 q.1 != q.1 then return none
    if r == .ne then
      let zero : Bool := match y with | .num 0 => true | _ => false
      fail E.final (if zero then
          w!"a function that is not $0$ can be one that is not zero everywhere, or one that is zero nowhere: write $f\\not\\equiv0$, or $f(x)\\ne0$ for all $x$"
        else w!"a function that is not a number $c$ can be one that is not $c$ everywhere, or one that is $c$ nowhere: write $f\\not\\equiv c$, or $f(x)\\ne c$ for all $x$")
  let st0 ← get
  let sc' : Scope := (w!"@t", a) :: sc
  let ds ← fnDomains mem sc' a 4096 [x] []
  let es ← if number then pure [] else fnDomains mem sc' a 4096 [y] []
  let part (l : List Tm) : List Tm := (l.filter (· != .tt)).eraseDups
  let same (u v : List Tm) : Bool := u.all v.contains && v.all u.contains
  -- (one set in two forms, `x^2+1\ne0\land0<x` and `0<x`: the bounds show it)
  let vals := (← get).values
  let known := (← scopeFacts sc).map (Tm.shift 1 0)
  let says (l : List Tm) : List Tm := ((part l).flatMap factsOf).filter (saysOf 0)
  let lies (u v : List Tm) : Bool := (says v).all (surely vals 24 (known ++ (says u).flatMap fun c => sureFacts [c]))
  let apart : Bool := !ds.isEmpty && !es.isEmpty && !same (part ds) (part es)
  -- (whether the domain `u` asks beyond the domain `v` only that integrals exist: a condition of the claim, `$F'=f$` for `F(x)=\int_0^xf(t)\,dt`)
  let integrals (u v : List Tm) : Bool := ((says u).filter fun c => !lies v [c]).all (asksIntegral 32)
  -- (of two forms of one set the shorter one is written, and the claim asks that the other function has a value there)
  let (range, asked, asked') : List Tm × List Tm × List Tm ← match apart, lies ds es, lies es ds with
    | false, _, _ => pure (part (ds ++ es), [], [])
    | _, true, true => pure (if (says es).length < (says ds).length then (part es, part ds, []) else (part ds, [], part es))
    | _, inX, inY =>
      if inX && integrals ds es then pure (part es, part ds, []) else
      if inY && integrals es ds then pure (part ds, [], part es) else
      fail E.final w!"the two functions of this equation are not defined on the same set: say where they are equal ($f=g$ on $D$, or $f(x)=g(x)$ for all $x\\in D$)"
  let dom := conjAll range
  if dom == .tt && !number && r != .equiv && asked.isEmpty && asked'.isEmpty then
    set st0
    return none
  let at_ (t : Tm) (asked : List Tm) : Tm := if asked.isEmpty then .app (shift 1 0 t) (.loc 0) else .guard (conjAll asked) (.app (shift 1 0 t) (.loc 0))
  let body ← relTm .eq (at_ p.1 asked, c) (if number then (shift 1 0 q.1, .real) else (at_ q.1 asked', c))
  let all := Tm.all a (if dom == .tt then body else .imp dom body)
  pure (some (if r == .ne then .not all else all))

/-- A chain of relations of which some sides are functions on `a` and the others numbers (`0\le f\le g`), at the point `loc 0`: `ts` are the
sides in the scope outside. -/
def fnChain (ts : List (Tm × Ty)) (rels : List Rel) : M Tm := do
  let vs : List (Tm × Ty) := ts.map fun t => match t.2 with
    | .fn _ c => (.app (shift 1 0 t.1) (.loc 0), c)
    | ty => (shift 1 0 t.1, ty)
  let ps ← ((vs.zip (vs.drop 1)).zip rels).mapM fun ((u, v), r) => relTm (if r == .equiv then .eq else r) u v
  pure (conjAll ps)

/-- Where the terms of the symbol `x` with a subscript exist, for a list, a family or an infinite sequence. -/
def indexRange (sc : Scope) (x : Codes) : M (Option ValueRange) := do
  let st ← get
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  let letter := if ← besideFamily x then none else lookupLocal sc x
  match letter with
  | some (_, t) =>
    if st.infSeqs.any fun (e, k) => k == x && here e then return some (.nat (st.firstIndex x))
    if let some (_, _, n, conds) := st.families.find? fun (e, k, _, _) => k == x && here e then
      return match t with | .fn a _ => some (.family a n conds) | _ => none
    return (st.seqs.find? (·.1 == x)).map fun (_, lo, hi) => .list lo hi
  | none =>
    let some (i, g) ← lookupFam x | return none
    if !g.family then return none
    let (_, ty, doms) ← withImplicit sc i g
    return match ty, doms.head? with
      | .fn a _, some (some p) => some (.defined a p)
      | .fn a _, _ => some (.total a)
      | _, _ => none

/-- Where the map `g` is defined at the argument number `k` of `n`: the domain of its signature (`f\colon D\to\mathbb{R}`, `a
function on $D$`), of its definition, or the type of the argument. With `family`, `g` is the letter of a family of the article (`f_t(x)`). `firsts`: the
subscripts and the arguments before this one, of which a domain may speak (`f_n(x)=\log(x-n)`). -/
def argumentRange (sc : Scope) (g : Codes) (k n : Nat) (family : Bool) (firsts : List MT := []) : M (Option ValueRange) := do
  let st ← get
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  let rec argTy : Nat → Ty → Option Ty
    | 0, .fn a _ => some a
    | i + 1, .fn _ b => argTy i b
    | _, _ => none
  let letter := if family && (← besideFamily g) then none else lookupLocal sc g
  match letter with
  | some (_, t) =>
    if family then return none
    let ty := argTy k t
    if let some a := ty then
      if a.bound then return some (.total a)
    let some d := (st.sigDoms.find? fun (e, h, _, _) => h == g && here e).map (·.2.2.1) <|>
      (st.argDoms.find? fun (e, h, _) => h == g && here e).map (·.2.2) | return ty.map .total
    let ds := if n == 1 then [d] else setFactors 8 d
    let some d := (if ds.length == n then ds[k]? else none) | return some .tuples
    if let some iv ← intervalType d then
      if ty == some iv.ty then return some (.total iv.ty)
    return some (match d with
      | .id s => if s == w!"\\mathbb{N}" then .nat 0 else if s == w!"\\mathbb{R}" then .total .real else .set d
      | _ => .set d)
  | none =>
    let found ← if family then lookupFam g else lookupGlob g
    let some (i, gl) := found | return none
    if gl.family != family then return none
    if st.openDoms.contains i then fail E.finding (openDomainText g)
    let k := if family then gl.indices + k else k
    let (_, ty, doms) ← withImplicit sc i gl
    let some a := argTy k ty | return none
    let some p := (doms[k]?).join | return some (.total a)
    -- (its domain may speak of the arguments before it: a range of one letter where these are letters of the scope or numerals)
    let low (c : Tm) : Tm := (List.range k).foldl (fun p _ => Tm.subst c 1 p) p
    if low (.num 0) == low (.num 1) then return some (.defined a (low (.num 0)))
    return some (match firsts.mapM (plainIndex sc 8) with
      | some ts => if ts.length == k then .defined a (ts.zipIdx.foldl (fun p (t, i) => Tm.subst t (k - i) p) p) else .tuples
      | none => .tuples)

/-- The relations among the conditions `cs` in which the letter `v` stands itself: `x>0` and `x<y` of `x`, not `f(x)>0`. -/
def relationsOf (v : Codes) (cs : List MT) : List (MT × List (Rel × MT)) :=
  let is (m : MT) : Bool := match m with | .id w => w == v | _ => false
  ((cs.flatMap fun c => match c with
    | .conj xs => xs | .land x y => [x, y] | c => [c]).filterMap fun c => match c with | .chain x rs => some (x, rs) | _ => none).filter
    fun (x, rs) => is x || rs.any (is ·.2)

/-- Whether the conditions `cs` give the letter `v` a bound from below, and one from above, for which `fixed` holds. -/
def boundSides (fixed : MT → Bool) (v : Codes) (cs : List MT) : Bool × Bool :=
  let is (m : MT) : Bool := match m with | .id w => w == v | _ => false
  let side (after : Bool) : Bool := (relationsOf v cs).any fun (x, rs) =>
    let up := rs.all fun r => r.1 == .le || r.1 == .lt
    let down := rs.all fun r => r.1 == .ge || r.1 == .gt
    let ms := x :: rs.map (·.2)
    match ms.findIdx? is with
    | some i => (up || down) && (if up == after then (ms.drop (i + 1)).any fixed else (ms.take i).any fixed)
    | none => false
  (side false, side true)

/-- Whether a set of numbers as the article writes it ends below, and above: `(true, false)` for `[0,\infty)`. -/
def setEnds (d : MT) : Bool × Bool :=
  match d with
  | .ival lo hi _ _ => (!isInfty false lo, !isInfty true hi)
  | .id s => if s == w!"\\mathbb{R}" || s == w!"\\mathbb{Z}" then (false, false) else (true, s != w!"\\mathbb{N}")
  | _ => let other := (Math.otherThanOf d).isNone; (other, other)

/-- Whether the text gives the letter `v` a bound from below, and one from above. -/
def saidSides (v : Codes) (cs : List MT) : Bool × Bool :=
  let or (p q : Bool × Bool) : Bool × Bool := (p.1 || q.1, p.2 || q.2)
  (relationsOf v cs).foldl (fun p (x, rs) => or p (match x, rs with
    | .id w, [(.mem, d)] => if w == v then setEnds d else (true, true)
    | _, [(.eq, _)] => (true, true)
    | _, _ => (false, false))) (boundSides (fun m => !isInfty true m && !isInfty false m) v cs)

/-- Whether the values at which a term exists end below, and above. -/
def ValueRange.ends : ValueRange → Bool × Bool
  | .nat first => (0 < first, false)
  | .total t => (t != .real, t != .real)
  | .set d => setEnds d
  | .family _ n cs => saidSides n cs
  | .defined _ p => (factsOf (match p with | .lam _ .tt b => b | p => p)).foldl (fun (a, b) c => match c with
      | .le x y | .lt x y => (a || y == .loc 0, b || x == .loc 0)
      | .app (.prim .isInt) _ | .not (.eq _ _) | .tt => (a, b)
      | .app (.prim .isNat) _ => (true, b)
      | _ => (true, true)) (false, false)
  | .list .. | .tuples => (true, true)

/-- A term with a letter in a subscript or as an argument: its symbol, the index or the argument, where it exists, and
whether the index or the argument has a letter that a quantifier (`some true`) or a sum, an integral or a set (`some false`)
inside binds. -/
structure ValueTerm where
  name : Codes
  at_ : MT
  range : ValueRange
  beside : Option Bool

/-- The terms among `uses` that have the letter `v` in a subscript or as an argument. -/
def valueRanges (sc : Scope) (v : Codes) (uses : List MT) : M (List ValueTerm) := do
  let mut found : List ValueTerm := []
  for u in uses do
    let mut here : List (Codes × MT × ValueRange) := []
    let (u, ws, quant) := MT.besideParts u
    match u with
    | .sub (.id x) e =>
      if MT.mentions v 32 e then
        if let some r ← indexRange sc x then here := [(x, e, r)]
    | .app g args =>
      let name : Option (Codes × Bool × List MT) := match g with
        | .id f | .sup (.id f) (.id _) => some (f, false, [])
        | .sub (.id f) i => some (f, true, subscripts i)
        | _ => none
      if let some (f, family, ixs) := name then
        for (a, k) in args.zipIdx do
          if MT.mentions v 32 a then
            if let some r ← argumentRange sc f k args.length family (ixs ++ args.take k) then here := here ++ [(f, a, r)]
    | _ => pure ()
    for (x, e, r) in here do
      let b := if ws.any fun w => MT.mentions w 32 e then some quant else none
      if !(found.any fun t => Math.sameTerm 32 e t.at_ && r.same t.range && b == t.beside) then found := found ++ [⟨x, e, r, b⟩]
  pure found

/-- The bounds `cs` of the text on the letter `v` as conditions on `loc 0` in the scope `sc` around it, where the other sides are numerals or letters of the scope. -/
def boundFacts (sc : Scope) (v : Codes) (cs : List MT) : List Tm :=
  let is (m : MT) : Bool := match m with | .id w => w == v | _ => false
  let chains : List (MT × List (Rel × MT)) := (cs.flatMap fun c => match c with
    | .conj xs => xs | .land x y => [x, y] | c => [c]).filterMap fun c => match c with | .chain x rs => some (x, rs) | _ => none
  chains.flatMap fun (x, rs) =>
    let ms := x :: rs.map (·.2)
    let at_ (i : Nat) : Option Tm := (ms[i]?).bind fun m => if is m then some (.loc 0) else match m with
      | .abs m => if is m then some (.abs (.loc 0)) else none
      | m => endTerm sc m
    rs.zipIdx.flatMap fun ((r, y), i) => match r with
      | .mem => if (ms[i]?).any is then (intervalFacts sc y).getD [] else []
      | .lt | .le | .gt | .ge => match at_ i, at_ (i + 1) with
        | some a, some b => [match r with | .lt => .lt a b | .le => .le a b | .gt => .lt b a | _ => .le b a]
        | _, _ => []
      | .ne => match at_ i, at_ (i + 1) with
        | some a, some b => [.not (.eq a b)]
        | _, _ => []
      | _ => []

/-- The conditions under which a formula with quantifiers in front holds: `x\ne1` of `$f(x)>g(x)$ for all $x>0$ with $x\ne1$`. -/
def premisesOf : Nat → MT → List MT
  | 0, _ => []
  | f + 1, m => match m with
    | .limp x y => x :: premisesOf f y
    | .quant true _ _ b => premisesOf f b
    | _ => []

/-- The number that a simple formula of real letters in the scope `sc` is: sums, products, powers with a numeral, and values of functions (`1+x^2`, `f(x)`). -/
def plainValue (sc : Scope) : Nat → MT → M (Option Tm)
  | 0, _ => pure none
  | f + 1, m => do
    let two (g : Tm → Tm → Tm) (x y : MT) : M (Option Tm) := do
      match ← plainValue sc f x, ← plainValue sc f y with
      | some a, some b => pure (some (g a b))
      | _, _ => pure none
    match m with
    | .num n => pure (some (.num n))
    | .id v => pure (match lookupLocal sc v with | some (i, .real) => some (.loc i) | _ => none)
    | .add x y => two .add x y
    | .minus x y => two .sub x y
    | .mul x y => two .mul x y
    | .frac x y => two .div x y
    | .neg x => do pure ((← plainValue sc f x).map .neg)
    | .abs x => do pure ((← plainValue sc f x).map .abs)
    | .sup (.id [101]) x => do
      if (lookupLocal sc [101]).isSome || (← lookupGlob [101]).isSome then pure none else
        pure ((← plainValue sc f x).map (.app (.prim (.realFn .exp))))
    | .sup x (.num n) => do pure ((← plainValue sc f x).map (.powNat · n))
    | .app (.id [64, 112, 97, 114, 101, 110]) [x] => plainValue sc f x
    | .app (.id g) [x] => do
      let some a ← plainValue sc f x | return none
      match lookupLocal sc g with
      | some (i, .fn .real .real) => pure (some (.app (.loc i) a))
      | some _ => pure none
      | none =>
        let some (i, gl) ← lookupGlob g | return none
        let (t, ty, _) ← withImplicit sc i gl
        pure (if ty == .fn .real .real then some (.app t a) else none)
    | _ => pure none

/-- Whether the set on which the function `x` of the article is defined comes from its formula alone (`St.formulaDoms`). -/
def fromFormula (sc : Scope) (x : Codes) : M Bool := do
  if (lookupLocal sc x).isSome then return false
  let st ← get
  let own ← lookupGlob x
  let family ← lookupFam x
  pure ((own.any fun (i, _) => st.formulaDoms.contains i) || family.any fun (i, _) => st.formulaDoms.contains i)

/-- What the letter `v` ranges over where the text gives it without a domain (`$x_i\ge0$ for all $i$`, `$f(x)\ge0$ for all $x$`): the
values at which the terms `uses` that have it as an index or an argument exist. Of a list `x_1,\ldots,x_n` these are the
integers from `1` to `n` (with `x_i<x_{i+1}`, those with `1\le i` and `i+1\le n`), of a family the indices that its
introduction or its definition says, of a map the elements of its domain. Terms that exist at different values do not say
it, nor does a term with two of the letters `vs` that the same words bind. `none`: no term says it. With `bound`, the text gives a
bound (`for all $x>0$`): a term of a definition at a formula of `v` (`f(2x)`) then asks for its value there, and says no more of `v`. The bounds are
those among `given`: with one of them (`for all $C>0$`) a term with another letter (`f(x+C)`) leaves nothing to ask, if this letter is one of `carry` and so
lies where the term exists, or if the bound is on the side where the values of the term end. `premises` are conditions that the text puts beside the
letter (`for all $x$ with $|x|<1$`) and that stay conditions of what it says: the terms exist under them. The findings are
final: another wording of the sentence would lose the range. -/
def valueDomain (sc : Scope) (vs : List Codes) (v : Codes) (uses : List MT) (bound : Bool := false) (given : List MT := []) (carry : List Codes := [])
    (premises : List MT := []) : M (Option ValueDomain) := do
  let found ← valueRanges sc v uses
  let later := (vs.dropWhile (· != v)).drop 1
  let alone (t : ValueTerm) : Bool := t.beside.isNone && !later.any fun w => MT.mentions w 32 t.at_
  let (below, above) := saidSides v given
  let asks (t : ValueTerm) : Bool :=
    let (lo, hi) := t.range.ends
    if (relationsOf v given).isEmpty then t.range.says || lo else !(carry.any fun w => MT.mentions w 32 t.at_) && ((lo && !below) || (hi && !above))
  let ranged := found.filter (·.range.says)
  let own := (ranged.filter alone).map fun t => (t.name, t.at_, t.range)
  -- (an interval type of the vocabulary: the letter is a number in the interval, where the text gives a bound, a term is taken at a formula of it, or
  -- a function of real numbers stands beside it, `$h(x)\ge f(x)$ for all $x$` with `f\colon[0,1]\to\mathbb{R}` and `h(x)=f(x)+\sqrt x`)
  let plain (t : Codes × MT × ValueRange) : Bool := offsetOf v t.2.1 == some 0 && match t.2.2 with | .total _ => true | _ => false
  let own ← if !bound && own.all plain then pure own else own.mapM fun (x, e, r) => do
    let iv ← match r with | .total ty => intervalOf ty | _ => pure none
    pure (x, e, (iv.map fun iv => ValueRange.set (.interval (.num iv.lo) (.num iv.hi))).getD r)
  let last : Codes := if v == w!"n" then w!"m" else w!"n"
  let give : Codes := w!": say what $" ++ v ++ w!"$ ranges over (for all $" ++
    (if Math.isIndexLetter v then w!"1\\le " ++ v ++ w!"\\le " ++ last else v ++ w!">0") ++ w!"$, for all $" ++ v ++ w!"\\in A$)"
  let int : MT := .id w!"\\mathbb{Z}"
  let at_ (k : Int) : MT := if k == 0 then .id v else if k < 0 then .minus (.id v) (.num (-k).toNat) else .add (.id v) (.num k.toNat)
  if let some t := found.find? fun t => t.beside == some false && asks t then
    fail E.final (w!"a term of $" ++ t.name ++ w!"$ has a letter beside $" ++ v ++ w!"$ that the formula binds" ++ give)
  match own with
  | [] =>
    if let some t := ranged.find? asks then
      fail E.final (w!"no term of $" ++ t.name ++ w!"$ has $" ++ v ++ w!"$ without another new letter" ++ give)
    let nats := found.filter fun t => match t.range with | .nat _ => true | _ => false
    if nats.isEmpty then return none
    -- (`a_{n+k}` for `k` in front of `n`: that the term exists is a condition on `n`)
    let nats := (nats.filter alone).filterMap fun t => match t.range with | .nat first => some (t.at_, first) | _ => none
    -- (`a_{n-1}` of an infinite sequence: from the index on at which it exists)
    let back := nats.foldl (fun b (e, first) => match offsetOf v e with | some k => max b ((first : Int) - k).toNat | none => b) 0
    -- (`a_{n^2}` of a sequence `(a_n)_{n\ge1}`)
    let more := nats.filterMap fun (e, first) => if (offsetOf v e).isSome || first == 0 then none else some (MT.chain (.num first) [(.le, e)])
    return some { base := .set (.id w!"\\mathbb{N}"), conds := (if back == 0 then [] else [.chain (.id v) [(.ge, .num back)]]) ++ more }
  | _ =>
    -- (of a definition at a letter whose range the text states, the claim asks that it has a value there: `$f(x,y)=f(y,x)$ for all $x>0$ and $y>0$`,
    -- `… for all $x$ and $y$ with $x^2+y^2\ne0$`)
    let premises := premises.map (MT.withNames [v])
    let own ← if (relationsOf v given).isEmpty && !(premises.any fun φ => MT.mentions v 32 φ && (MT.valueTerms v 64 φ).isEmpty) then pure own else
      own.filterM fun (x, _, r) => do
      match r with
      | .tuples => pure !(← fromFormula sc x)
      | _ => pure true
    if own.isEmpty then return none
    if let some (x, _, _) := own.find? fun (_, _, r) => match r with | .tuples => true | _ => false then
      fail E.final (w!"$" ++ x ++ w!"$ is defined on a set of pairs, or its domain at one argument depends on another" ++ give)
    -- (the terms at the letter itself, or at an index next to it)
    let direct (e : MT) (r : ValueRange) : Bool := match r, offsetOf v e with
      | .list .., some _ => true
      | _, some k => k == 0
      | _, none => false
    let at0 := own.filter fun (_, e, r) => direct e r
    let vals := (← get).values
    let known := (← scopeFacts sc).map (Tm.shift 1 0)
    -- (the bounds that the text gives leave nothing to ask, `$f'(x)=g(x)$ for all $x>0$` with `\log x` and `\frac1x`)
    let said := (boundFacts sc v (given ++ premises)).flatMap fun c => sureFacts [c]
    -- (the index of definitions with integers alone is one)
    let isInt : Tm := .app (.prim .isInt) (.loc 0)
    let ints : Bool := !at0.isEmpty && at0.all fun (_, _, r) => ((r.facts sc).getD []).contains isInt
    let covers (r : ValueRange) : Bool := match r.facts sc with
      | some cs => !said.isEmpty && cs.all (surely vals 24 (known ++ (if ints then isInt :: said else said)))
      | none => false
    let mut stated := false
    let mut at0 := at0
    if let (x, _, r) :: rest := at0 then
      if rest.any (fun (_, _, r') => !r.alike sc r') && at0.all (covers ·.2.2) then stated := true else
      if let some (y, _, _) := rest.find? fun (_, _, r') => !r.agrees sc vals (known ++ said) r' then
        -- (a set that the text writes, `f\colon[0,1]\to\mathbb{R}`, on which the formulas of the other functions have a value, `\sqrt x`)
        let mut written : List (Codes × MT × ValueRange) := []
        for (z, e, q) in at0 do
          if !(← fromFormula sc z) then written := written ++ [(z, e, q)]
        let apart : Codes := w!"the terms of $" ++ x ++ w!"$ and of $" ++ y ++ w!"$ do not exist for the same values" ++
          (if !said.any (saysOf 0) then give else w!", and one of them does not exist for all values in the range that the text gives: leave these out of it (for all $" ++ v ++
            (if Math.isIndexLetter v then w!"\\ge1$ with $" ++ v ++ w!"\\ne2" else w!">0$ with $" ++ v ++ w!"\\ne1") ++ w!"$, for all $" ++ v ++ w!"\\in A$)")
        let some (_, _, q) := written.head? | fail E.final apart
        if !(at0.all fun (z, _, q') => if written.any (·.1 == z) then q.agrees sc vals (known ++ said) q' else q.within sc vals (known ++ said) q' true) then fail E.final apart
        at0 := written
    let others := own.filter fun (_, e, r) => !direct e r
    -- (what the other terms need of the letter)
    let mut conds : List MT := []
    for (x, e, r) in others do
      match r with
      | .list lo hi => conds := conds ++ [.chain lo [(.le, e), (.le, hi)]]
      | .set d =>
        -- (a value of a map into the domain lies in it)
        let st ← get
        let into : Bool := match e with
          | .app (.id g) _ => st.sigDoms.any fun (en, h, _, c) => h == g && (en == st.curEnv || st.curProved == some en) && Math.sameTerm 32 c d
          | _ => false
        if !into then conds := conds ++ [.chain e [(.mem, d)]]
      | .family _ n cs =>
        let up := match offsetOf v e with | some k => 0 < k | none => false
        let whole := (offsetOf v e).isSome
        conds := conds ++ (cs.filter fun c => match c with
          | .chain (.id w) [(.mem, .id s)] => !(w == n && whole && (s == w!"\\mathbb{Z}" || (up && s == w!"\\mathbb{N}")))
          | .chain (.id w) [(.ge, _)] | .chain (.id w) [(.gt, _)] => !(w == n && up)
          | _ => true).map (MT.substId n e 32)
      -- (an argument that is no number, a set `\lambda(\{x : |x|\le v\})`, says nothing of `v`)
      | .defined ty _ => if !bound && ty == .real then
          -- (`$g(f(x))\ge0$ for all $x$` with `\log` and `1+x^2`: the argument lies in the domain for every `x`)
          let at_ ← plainValue ((v, .real) :: sc) 16 e
          let asksNothing : Bool := match at_, r.facts sc with
            | some t, some cs => cs.all fun c => surely vals 24 known (Tm.subst t 0 (Tm.shift 1 1 c))
            | _, _ => false
          if !asksNothing then fail E.final (w!"an index or an argument of $" ++ x ++ w!"$ is a formula of $" ++ v ++ w!"$" ++ give)
      | _ => pure ()
    if stated then return some { base := if ints then .set int else .type .real none, conds } else
    match at0 with
    | [] =>
      -- (only in a formula: an integer in an index, a real number in an argument)
      let inIndex := others.any fun (_, _, r) => match r with | .list .. => true | .family t _ _ => t == .real | _ => false
      if inIndex then return some { base := .set int, conds }
      if Math.isIndexLetter v || others.any (fun (_, _, r) => match r with | .total _ => true | _ => false) then return none
      return some { base := .set (.id w!"\\mathbb{R}"), conds }
    | (_, _, r) :: _ =>
      match r with
      | .list lo hi =>
        let ks := at0.filterMap fun (_, e, _) => offsetOf v e
        let least := ks.foldl min (ks.headD 0)
        let greatest := ks.foldl max (ks.headD 0)
        if least == 0 && greatest == 0 then return some { base := .ints lo hi, conds }
        return some { base := .set int, conds := [.chain lo [(.le, at_ least)], .chain (at_ greatest) [(.le, hi)]] ++ conds }
      | .set d => return some { base := .set d, conds }
      | .family ty n cs =>
        let cs := cs.map (MT.substId n (.id v) 32)
        let isBase (c : MT) : Bool := match c with | .chain (.id w) [(.mem, _)] => w == v | _ => false
        match cs.find? isBase with
        | some (.chain _ [(_, d)]) =>
          let i := (cs.findIdx? isBase).getD 0
          return some { base := .set d, conds := cs.take i ++ cs.drop (i + 1) ++ conds }
        | _ => return some { base := if ty == .real then .set (.id w!"\\mathbb{R}") else .type ty none, conds := cs ++ conds }
      | .defined ty p => return some { base := .type ty (some p), conds }
      | .total ty => return some { base := .type ty none, conds }
      | _ => return none

/-- The mark of the last term of a sum in the domain of a letter (`withEnds`). -/
def endMark : Codes := w!"@end"

/-- The first or the last term of the sums and products of a formula that begin or end at the letter `v`: `a_v` of `\sum_{k=0}^va_k`, of
`\prod_{k=v}^\infty a_k` and of `\sum_{j=0}^v\sum_{k=0}^ja_k`. -/
def endTerms (v : Codes) : Nat → MT → List MT
  | 0, _ => []
  | f + 1, m =>
    let binds : Bool := match m with
      | .bigop _ w _ _ _ | .int _ _ _ w | .limit w _ _ | .image _ w _ => w == v
      | .quant _ vs _ _ => vs.contains v
      | .mapsto p _ | .setOf p _ _ | .setCond p _ => MT.mentions v 32 p
      | _ => false
    let is (m : MT) : Bool := match m with | .id w => w == v | _ => false
    if binds then [] else
    (match m with
      | .bigop _ w lo hi b =>
        if !(is lo || is hi) then [] else (MT.valueTerms w 64 b ++ endTerms w f b).filterMap fun u => match u with
          | .sub (.id x) (.id i) => if i == w then some (.sub (.id x) (.id v)) else none
          | _ => none
      | _ => []) ++ (MT.children m).flatMap (endTerms v f)

/-- The domain `d` of the letters `vs` with the terms of the formulas `fs` that say it (`Math.withUses`). For a letter that no term has in a subscript, these are
the last terms of the sums (`endTerms`), with a mark. -/
def withEnds (vs : List Codes) (fs : List MT) (d : MT) (later : List Codes := []) : MT :=
  let d' := Math.withUses vs fs d later
  let (dflt, uses, ls) := (Math.valueUses d').getD (d', [], later)
  let (dom, isAlone) := Math.aloneOf dflt
  if !isAlone || !Math.isBareDomain dom then d' else
  let ends := (vs.filter fun v => fs.all fun m => (MT.valueTerms v 64 m).isEmpty).flatMap fun v => fs.flatMap (endTerms v 64)
  if ends.isEmpty then d' else .app (.id w!"@values") (dflt :: .tuple (ls.map .id) :: (uses ++ ends.map fun t => .app (.id endMark) [t]))

/-- The terms with the mark of `withEnds`. -/
def endsOf (uses : List MT) : List MT := uses.filterMap fun u => match u with
  | .app (.id s) [t] => if s == endMark then some t else none
  | _ => none

/-- Whether a term with the range `r` exists at integers only: one of a list or a sequence, also of a sequence that the article defines (`For $1\le k\le n$ let $s_k=x_k^2$.`) or
that a result binds (`For every integer $n\ge1$ let $a_n$ be a real number.`). -/
def ValueRange.integers : ValueRange → Bool
  | .nat _ | .list .. => true
  | .defined .real p => (factsOf (match p with | .lam _ .tt b => b | p => p)).any fun c => match c with
    | .app (.prim .isInt) (.loc 0) | .app (.prim .isNat) (.loc 0) => true
    | _ => false
  | .family .real n cs => cs.any fun c => match c with
    | .chain (.id w) [(.mem, .id r)] => w == n && (r == w!"\\mathbb{Z}" || r == w!"\\mathbb{N}")
    | _ => false
  | _ => false

/-- Whether the letter `v` is an integer by its place in the formulas `fs`: at the index of a list or a sequence, or at the end of a sum, a product or a list (`atList`). -/
def atIndex (sc : Scope) (v : Codes) (fs : List MT) : M Bool := do
  let st ← get
  if fs.any (atList st v 64) then return true
  let names : List Codes := (fs.flatMap (MT.valueTerms v 64)).filterMap fun u => match (MT.besideParts u).1 with
    | .sub (.id x) i => if ofIndex v 8 i then some x else none
    | _ => none
  let ranges ← names.eraseDups.mapM fun x => tryCatch (indexRange sc x) fun _ => pure none
  set st
  return ranges.any fun r => r.any (·.integers)

/-- The letters below a maximum or a supremum (`wholeLetters`), also `l` of `\sup_{l\ge1}|s_l|` after `For $k\ge1$ let $s_k=\sum_{i=1}^kx_i$.` -/
def wholeUnder (sc : Scope) (name : Codes) (vs : List (Codes × MT)) (e : MT) : M (List (Codes × MT)) := do
  let defined ← vs.mapM fun (v, _) => do
    let whole ← if Math.isIndexLetter v then pure false else atIndex sc v [e]
    pure (if whole then [v] else [])
  wholeLetters name vs e defined.flatten

/-- What an index letter `v` ranges over that the text gives without a domain `d` (`for all $n$`) and that no term has in a subscript (`valueDomain`): the indices of the
last terms `ends` of the sums, `n` of `$\sum_{k=0}^na_k\ge0$ for all $n$`. Where there are none, the indices of the sequences of the scope whose index has this letter: it is the
one of `Let $(a_n)$ be a sequence`, as in `$a_0\le n$ for some $n$`. The letter is an integer, and a family with other indices does not say what it is. A letter that the
article declares has its kind from there. Of a letter whose name does not say that it is an integer, only the last terms do, `l` of `$\sum_{k=0}^la_k\ge0$ for all $l$`. -/
def indexDomain (sc : Scope) (v : Codes) (d : MT) (ends : List MT) : M (Option ValueDomain) := do
  let (dom, isAlone) := Math.aloneOf d
  let st ← get
  if !isAlone || !Math.isBareDomain dom || (!Math.isIndexLetter v && ends.isEmpty) || st.letters.contains v then return none
  let integers (r : ValueRange) : Bool := match r with
    | .nat _ | .list .. => true
    | .defined .real p => (factsOf (match p with | .lam _ .tt b => b | p => p)).any fun c => match c with
      | .app (.prim .isInt) (.loc 0) | .app (.prim .isNat) (.loc 0) => true
      | _ => false
    | _ => false
  let ofEnds ← ends.filterM fun t => do pure ((← valueRanges sc v [t]).any fun u => integers u.range)
  let ofSeqs : List MT := (st.seqIndex.filter fun (e, x, n, _) =>
    n == v && (e == st.curEnv || st.curProved == some e) && (lookupLocal sc x).isSome).map fun (_, x, _, _) => .sub (.id x) (.id v)
  let terms := if !ofEnds.isEmpty then ofEnds else if Math.isIndexLetter v then ofSeqs else []
  if terms.isEmpty then return none
  valueDomain sc [v] v terms

/-! ### Limits and derivatives at the end of a domain

`$\lim_{x\to0}f(x)$` of a function `$f\colon[0,1]\to\mathbb{R}$` is the limit within `[0,1]`: the text says nothing of `f` at negative numbers. So is what else
the text says of `f` near a point (`\lim_{x\to0}f(x)=\infty`, `$f(x)=O(x)$ as $x\to0$`), and the derivative `f'(0)` is one-sided. A definition with a domain has it
in its value; a function that a sentence binds is a function on the line with the set that the text names (`St.sigDoms`). -/

/-- The arguments with the letter `v` that functions with a domain of their own have in `body`, each with the domain as written: `x` and `[0,1]` for `f(x)`,
`a+h` and `[0,1]` for `f(a+h)`. An argument with a letter that the formula binds inside stays without one. -/
def signedPoints (sc : Scope) (v : Codes) (body : MT) : M (List (MT × MT)) := do
  let mut out : List (MT × MT) := []
  for u in MT.valueTerms v 64 body do
    let (u, ws, _) := MT.besideParts u
    let g : Option (Codes × List MT) := match u with
      | .app (.id g) args => some (g, args)
      | .app (.sup (.id g) (.id p)) args => if p.all (· == 39) then some (g, args) else none
      | _ => none
    if let some (g, args) := g then
      if (lookupLocal sc g).isSome then
        for (a, k) in args.zipIdx do
          if MT.mentions v 32 a && !(ws.any fun w => MT.mentions w 32 a) then
            if let some (.set d) ← argumentRange sc g k args.length false then
              if !(out.any fun (b, e) => Math.sameTerm 32 a b && Math.sameTerm 32 d e) then out := out ++ [(a, d)]
  pure out

/-- What `x` reads needs the letters `ns` of a domain (`a` and `b` of `f\colon[a,b]\to\mathbb{R}`). One that the result has bound and the claim has not among its
variables is undefined here, and the claim is read again with it (`St.needed`). -/
def withLetters (sc : Scope) (ns : List Codes) (x : M (List Tm)) : M (List Tm) := do
  let st ← get
  let lacking := (ns.filter fun n => (lookupLocal sc n).isNone && st.envBinders.any fun b => b.name == n && (match b.ty with | .kind _ => false | _ => true)).eraseDups
  match lacking with
  | [] => x
  | n :: _ => do
    modify fun st => { st with needed := st.needed ++ lacking }
    fail E.undefined n

/-- Whether the condition `c` on `loc 0` holds at all points near the number `a` but `a` itself: a bound by another numeral, `0<x` near `1`. -/
def nearHolds (a c : Tm) : Bool :=
  let num (t : Tm) : Option Int := match t with
    | .num n => some n
    | .neg (.num n) => some (-(n : Int))
    | _ => none
  match num a, c with
  | some a, .lt x (.loc 0) | some a, .le x (.loc 0) => (num x).any (· < a)
  | some a, .lt (.loc 0) y | some a, .le (.loc 0) y => (num y).any (a < ·)
  | _, .not (.eq (.loc 0) y) | _, .not (.eq y (.loc 0)) => y == a || (num y).isSome && (num a).isSome
  | _, _ => false

/-- The domain as one set of the article, for the binder that the text could have written (`for all $1\le i\le n$`), or the
type with the domain of a definition. -/
def ValueDomain.close (v : Codes) (d : ValueDomain) : M (MT ⊕ (Ty × Option Tm)) :=
  let x : MT := .id Math.valueVar
  let cs := d.conds.map (MT.substId v x 32)
  match d.base, cs with
  | .ints lo hi, _ => pure (.inl (.setOf x (.id w!"\\mathbb{Z}") (.chain lo [(.le, x), (.le, hi)] :: cs)))
  | .set s, [] => pure (.inl s)
  | .set s, _ => pure (.inl (.setOf x s cs))
  | .type ty p, [] => pure (.inr (ty, p))
  | .type .., _ => fail E.final (w!"a term is taken at a formula of $" ++ v ++ w!"$: say what $" ++ v ++ w!"$ ranges over (for all $" ++ v ++ w!"\\in A$)")

/-- The condition that the letter `v` lies in the domain `d` of a binder, as a formula: an interval by its bounds
(`$b\ge0$` is the binder of `b` over `[0,\infty)`, and the condition `b\ge0`), another domain by membership. -/
def boundsOf (v : Codes) (d : MT) : MT :=
  let d := (Math.aloneOf d).1
  let isInf (m : MT) : Bool := match m with | .id n => n == w!"\\infty" | _ => false
  match d with
  | .ival lo hi lopen hopen =>
    let lower : Option (Rel × MT) := match lo with
      | .neg m => if isInf m then none else some (if lopen then .gt else .ge, lo)
      | _ => some (if lopen then .gt else .ge, lo)
    let upper : Option (Rel × MT) := if isInf hi then none else some (if hopen then .lt else .le, hi)
    match lower, upper with
    | some (r, a), some (r', b) => .conj [.chain (.id v) [(r, a)], .chain (.id v) [(r', b)]]
    | some l, none => .chain (.id v) [l]
    | none, some u => .chain (.id v) [u]
    | none, none => .chain (.id v) [(.mem, d)]
  | _ => match Math.otherThanOf d with
    | some [b] => .chain (.id v) [(.ne, b)]
    | some bs => .conj (bs.map fun b => .chain (.id v) [(.ne, b)])
    | none => .chain (.id v) [(.mem, d)]

/-- Whether the conditions `cs` give the letter `v` a first and a last value, or a set, that do not depend on the letters `vs`
that they introduce (`1\le i<j\le n` for `i` and for `j`; `i<j` for neither). -/
def boundedBoth (vs : List Codes) (v : Codes) (cs : List MT) : Bool :=
  -- (`g_*`, `x_0` and `\hat g` are other numbers than `g` and `x`)
  let fixed (m : MT) : Bool := !isInfty true m && !isInfty false m && match m with
    | .hat (.id _) => !(symKey m).any vs.contains
    | _ => !(openNames 32 [] m).any vs.contains
  let named : Bool := (relationsOf v cs).any fun (x, rs) => (match x with | .id w => w == v | _ => false) && match rs with
    | [(.mem, _)] => true
    | [(.eq, m)] => fixed m
    | _ => false
  let (below, above) := boundSides fixed v cs
  named || (below && above)

/-- The letters that the quantifiers of a formula, its sums, integrals and sets bind and that take care of the terms that have one of them beside `v`:
they lie where these terms exist (without a domain, or with a bound on one side), or the text gives them a range with `v` (`$\sum_{i=1}^{n-k}x_{i+k}$`).
A quantifier counts if it is of the sort of the one of `v`, which `isAll` is: in `there is $C>0$ with $f(x+C)\ge f(x)$ for all $x\ge0$`, for an `f` on `[0,1]`,
there is no such `x` for `C=2`. What an implication assumes has the other sort. -/
def rangedLetters (v : Codes) : Nat → Bool → MT → List Codes
  | 0, _, _ => []
  | f + 1, isAll, m =>
    let here : List Codes := match m with
      | .quant q vs d _ =>
        if q != isAll then [] else
        if (Math.valueUses d).isSome || MT.mentions v 32 d then vs
        else if Math.boundAlone d then vs.filter fun w => !boundedBoth vs w [boundsOf w d] else []
      | .bigop _ w lo hi _ | .int lo hi _ w => if MT.mentions v 32 lo || MT.mentions v 32 hi then [w] else []
      | .setOf p d cs => if (d :: cs).any (MT.mentions v 32) then MT.names 16 p else []
      | _ => []
    here ++ match m with
      | .limp a b => rangedLetters v f (!isAll) a ++ rangedLetters v f isAll b
      | .lnot a => rangedLetters v f (!isAll) a
      | m => (MT.children m).flatMap (rangedLetters v f isAll)

/-- Whether the bounds `cs` of the text on `v` (`$x\ge2$`) already say that `v` is at least `m` (`lower`) or at most `m`, or
strictly so (`strict`): numerals are compared, other bounds are the same term. -/
def impliedBound (cs : List MT) (v : Codes) (lower strict : Bool) (m : MT) : Bool :=
  let chains : List (MT × List (Rel × MT)) := (cs.flatMap fun c => match c with
    | .conj xs => xs | .land x y => [x, y] | c => [c]).filterMap fun c => match c with | .chain x rs => some (x, rs) | _ => none
  -- (the neighbours of `v`: whether each is below it, strictly, and the term)
  let sides : List (Bool × Bool × MT) := chains.flatMap fun (x, rs) =>
    let ms := x :: rs.map (·.2)
    (rs.zipIdx.flatMap fun ((r, y), i) =>
      let a := ms.getD i y
      let is (m : MT) : Bool := match m with | .id w => w == v | _ => false
      let up := r == .le || r == .lt
      let down := r == .ge || r == .gt
      let st := r == .lt || r == .gt
      if !(up || down) then [] else
      (if is y then [(up, st, a)] else []) ++ (if is a then [(down, st, y)] else []))
  sides.any fun (below, st, a) => below == lower && match Math.numeralOf a, Math.numeralOf m with
    | some (p, q), some (p', q') =>
      let l := p * (q' : Int)
      let r := p' * (q : Int)
      (if lower then r < l else l < r) || (l == r && (st || !strict))
    | _, _ => Math.sameTerm 32 a m && (st || !strict)

/-- The conditions on `v` of the domain that its terms say (`valueDomain`), without those that the bounds `cs` of the text
say already, and the domain of a definition. -/
def ValueDomain.beyond (d : ValueDomain) (v : Codes) (cs : List MT) : List MT × Option Tm :=
  let int : MT := .chain (.id v) [(.mem, .id w!"\\mathbb{Z}")]
  let below (strict : Bool) (m : MT) : List MT :=
    if isInfty false m || impliedBound cs v true strict m then [] else [.chain (.id v) [(if strict then .gt else .ge, m)]]
  let above (strict : Bool) (m : MT) : List MT :=
    if isInfty true m || impliedBound cs v false strict m then [] else [.chain (.id v) [(if strict then .lt else .le, m)]]
  match d.base with
  | .ints lo hi => ((if Math.isIndexLetter v then [] else [int]) ++ below false lo ++ above false hi ++ d.conds, none)
  | .set s =>
    let own : List MT := match s with
      | .ival lo hi l h => below l lo ++ above h hi
      | .interval lo hi => below false lo ++ above false hi
      | .id r => if r == w!"\\mathbb{R}" || (r == w!"\\mathbb{Z}" && Math.isIndexLetter v) then [] else [.chain (.id v) [(.mem, s)]]
      | _ => [.chain (.id v) [(.mem, s)]]
    (own ++ d.conds, none)
  | .type _ p => (d.conds, p)

/-- Whether the scope, the result, the running text or a definition says what the letter `j` is. -/
def explained (sc : Scope) (st : St) (j : Codes) : Bool :=
  (lookupLocal sc j).isSome || st.defines j || st.envBinders.any (·.name == j) || st.fixed.any (·.2.name == j)

/-- The letters of a formula, a letter with a number below it as one name (`x_1`). -/
def letterNames : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with
    | .id n => [n]
    | .sub (.id _) (.num _) => (symKey m).toList
    | .sub (.id _) i => letterNames f i
    | m => (MT.children m).flatMap (letterNames f)

/-- What `h(…)` is for a number `h` that a phrase names with the variables on which it depends (`there is a constant $C=C(n)$`). -/
inductive NamedNumber where
  /-- `C(n)`: the number itself. -/
  | value (m : MT)
  /-- `C(1+x)`: a product. -/
  | factor
  /-- `C(n+1)`, `C(3)`: nothing that the phrase names. -/
  | unclear

/-- `h(args)` where `h` is such a number (`St.aliases`); `none`: it is none. -/
def namedNumber (als : List (Codes × List Codes × MT)) (h : MT) (args : List MT) : Option NamedNumber := do
  let k ← symKey h
  let own := als.filter (·.1 == k)
  if own.isEmpty then none else
  match (args.mapM symKey).bind fun ks => own.find? (·.2.1 == ks) with
  | some a => some (.value a.2.2)
  | none =>
    let sum : Bool := match args with
      | [.add _ _] | [.minus _ _] => true
      | _ => false
    some (if sum && !(args.flatMap (letterNames 32)).any (own.flatMap (·.2.1)).contains then .factor else .unclear)

/-- Whether `h(a)` is a product before an exponent or the sign of a factorial, which are then of the bracket alone. -/
def isProduct (sc : Scope) (h a : MT) : M Bool := do
  match namedNumber (← get).aliases h [a] with
  | some .factor => pure true
  | some _ => pure false
  | none => productHead sc 8 h

/-- The type of what stands before the bracket of `h(a)`, if `h(a)` is a product before an exponent or the sign of a factorial: `.real` for a number, also where
`isProduct` does not know the form of `h`, which `typeOf` elaborates by itself (`$\pi(R-r)^2$`, `$\sin(x)(x+1)^2$`, `$f'(x)(x-a)^2$`, `$a_n(n+1)^2$` with a sequence
that the article defines), and the type of an element of a structure. `some none`: `h` is no factor (`$f(x)^2$`, `$\sin(x)^2$`); `none`: not known here. -/
def factorTy (typeOf : MT → M Ty) (sc : Scope) (h a : MT) : M (Option (Option Ty)) := do
  if ← isProduct sc h a then return some (some .real)
  let st0 ← get
  if (namedNumber st0.aliases h [a]).isSome then return none
  let t? ← tryCatch (some <$> typeOf h) fun (_ : Err) => pure none
  set st0
  match t? with
  | some t => if ← numTy t then pure (some (some .real)) else some <$> elementTy t
  | none => pure none

/-- Whether an argument is a letter or a numeral: `Q(\nu)` with a number `Q` is a product, or a name that says on what the number depends. -/
def isSingle : MT → Bool
  | .id _ | .sub (.id _) _ | .num _ => true
  | _ => false

/-- The finding about `n(a)` for a number `n` and such an argument. -/
def numberBefore (n : Codes) : Codes :=
  n ++ w!"(…) is a product or a name that states what it depends on: write the product without parentheses, or introduce the name as `there is $" ++ n ++ w!"=" ++ n ++ w!"(…)$`"

/-- A name of several letters, `\operatorname{ord}`, `\operatorname{ord}_p`. -/
def isWordName (n : Codes) : Bool :=
  let b := n.takeWhile (· != 95)
  1 < b.length && b.all fun c => (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90)

/-- The finding about a name that nothing introduces and that the sentence writes only in front of parentheses, `f` in `If $f(2x)=1$, then $f(4x)=2$.`: a
function, or a letter with a factor behind it. -/
def functionBefore (n : Codes) : Codes :=
  let b := n.takeWhile (· != 95)
  let name : Codes := if isWordName n then w!"\\operatorname{" ++ b ++ [125] ++ n.drop b.length else n
  n ++ w!" is not defined: say before what function it is (Let $" ++ name ++ w!"\\colon\\mathbb{R}\\to\\mathbb{R}$ be a function.)" ++
    (if n.length == 1 then w!", or, where $" ++ n ++ w!"(…)$ is a product, that $" ++ n ++ w!"$ is a number (Let $" ++ n ++ w!"$ be a real number.)" else [])

/-- Whether a name can be the one of a letter: not a command that is none, `\hspace`, `\top` or one that the article has not defined. Marks and fonts name letters, `\hat{x}`, `\mathbf{x}`. -/
def canBeLetter (n : Codes) : Bool := match n with
  | [] => false
  | 92 :: w =>
    -- (`\tag*`, of which the lexer leaves the star and the label)
    if w.reverse.take 2 == [125, 123] || w.getLast? == some 42 then false else
    let cmd := w.takeWhile Lex.isLetter
    cmd.length < (w.takeWhile fun c => c != 95).length || Math.greekNames.contains cmd ||
      [w!"hbar", w!"hslash", w!"imath", w!"jmath", w!"wp", w!"aleph", w!"beth", w!"gimel", w!"daleth", w!"eth", w!"digamma", w!"varkappa"].contains cmd
  | _ => true

/-- The finding about a word that a formula writes letter by letter, `$x>1 and y>2$`, `$sin x>0$`. `line`: a word of the line, and not the name of a function. -/
def spelledText (line : Bool) (word : Codes) : Codes :=
  w!"a formula has the letters `" ++ word ++ w!"` side by side, and letters in a formula are factors: " ++
    (if line then w!"write the word as `\\text{ " ++ word ++ w!" }`, or end the formula in front of it" else w!"write the function with its command, `\\" ++ word ++ w!"`") ++
    w!" (for a product, put `\\,` between the factors)"

/-- The finding about the letter `d` of `$\frac{d}{dx}f(x)$` or `$df(x)$` that nothing introduces. -/
def differentialText (v : Codes) : Codes :=
  w!"nothing says what $" ++ v ++ w!"$ is, and in front of another letter it can be the sign of a derivative or of a differential, which is not read: write the derivative as `$f'(x)$`, or introduce the number (Let $" ++
    v ++ w!"$ be a real number.)"

/-- A letter that a condition uses and nothing introduces is a number (`St.makeNumber`). Not a name of several letters, and not a letter that the sentence
writes only in front of parentheses, `f` in `If $f(2x)=1$, then $f(4x)=2$.`: these are functions, which the text has to introduce. Not a command that names no letter either, `$x>1\foo$`, and
not the letters of a word, `$x>1 and y>2$`. -/
def newNumber (v : Codes) : M Unit := do
  let base := v.takeWhile fun c => c != 95 && c != 39 && c != 94
  if (← get).headOnly.contains base then fail E.finding (functionBefore v)
  if isWordName v || !canBeLetter v then fail E.undefined v
  if let some (_, w) := (← get).spelled.find? (·.1 == base) then fail E.finding (if w == base then differentialText v else spelledText (!Grammar.bareFunctions.contains w) w)
  modify (·.makeNumber v)

/-- Whether a formula has the letter `v` as an argument (`f(v)`, `f(v+1)`) or as an index (`x_v`), where no quantifier of the formula
binds it. -/
def isArgument (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .quant _ vs d b => !vs.contains v && (isArgument v f d || isArgument v f b)
    | .sub (.id _) (.num _) => false
    | .sub b i => (letterNames 32 i).contains v || isArgument v f b || isArgument v f i
    | .app (.id g) args => (g.head? != some 64 && args.any fun a => (letterNames 32 a).contains v) || args.any (isArgument v f)
    | .app (.sup (.id _) (.id p)) args => (p.all (· == 39) && args.any fun a => (letterNames 32 a).contains v) || args.any (isArgument v f)
    | m => (MT.children m).any (isArgument v f)

/-- `$f(x)<f(y)$ for all $x<y$`, `$x_i<x_j$ for all $i<j$`: the words after `for all` introduce the second letter of a bound too, where
nothing says what it is and the formula has it as an argument or as an index. The quantifier with both letters; `none`: there is no such
letter. -/
def bindLoose (known : Codes → Bool) (isAll : Bool) (vs : List Codes) (d body : MT) : Option MT :=
  if !Math.boundAlone d then none else
  let bound := vs.flatMap fun v => letterNames 32 (boundsOf v (Math.aloneOf d).1)
  match bound.find? fun j => !vs.contains j && !known j && isArgument j 64 body with
  | none => none
  | some j =>
    let inner : MT := .quant isAll vs d body
    some (.quant isAll [j] (Math.withUses [j] [body] (Math.alone (if Math.isIndexLetter j then Math.unstatedReals else .id w!"\\mathbb{R}"))) inner)

/-- The derivative operators in front of a function: `\partial_x`, `\partial_1`,
`\partial_x^2`, `\partial_x\partial_y` (each `some` subscript) and `\Delta` (`none`). -/
def derivOps : Nat → MT → Option (List (Option MT))
  | 0, _ => none
  | f + 1, m =>
    match m with
    | .sub (.id d) i => if d == w!"\\partial" then some [some i] else none
    | .sup (.sub (.id d) i) (.num k) =>
      if d == w!"\\partial" && 1 ≤ k && k ≤ 4 then some (List.replicate k (some i)) else none
    | .id d => if d == w!"\\Delta" then some [none] else none
    | .mul a b => do
      let x ← derivOps f a
      let y ← derivOps f b
      some (x ++ y)
    | _ => none

/-- The operators and the function they apply to, through nested products
(`\partial_x(\partial_y f(x,y))`, `\partial_x\partial_y f`). -/
def gatherDeriv : Nat → List (Option MT) → MT → List (Option MT) × MT
  | 0, ops, m => (ops, m)
  | f + 1, ops, m =>
    match m with
    | .mul a b =>
      match derivOps 8 a with
      | some more => gatherDeriv f (ops ++ more) b
      | none => (ops, m)
    | _ => (ops, m)

/-- `\frac{\partial f}{\partial x}` as `\partial_x f`. -/
def fracDeriv : MT → Option MT
  | .frac (.mul (.id d) fn) (.mul (.id d') (.id x)) =>
    if d == w!"\\partial" && d' == w!"\\partial" then some (.mul (.sub (.id d) (.id x)) fn) else none
  | _ => none

/-- The number of real arguments of a real function of several real variables. -/
def realArity : Ty → Option Nat
  | .fn .real .real => some 1
  | .fn .real r => (realArity r).map (· + 1)
  | _ => none

/-- `F` applied to arguments. -/
def applyN (F : Tm) (args : List Tm) : Tm := args.foldl (fun acc a => .app acc a) F

/-- The translates of a set `K` of `ℝˢ` by the integer lattice: `λ x, ∃ m ∈ ℤˢ, K (x - m)`
(the support of a periodic function in `K`, on the torus). -/
def latticeSet (s : Nat) (K : Tm) : Tm :=
  let xs := (List.range s).map fun l => Tm.loc (2 * s - 1 - l)
  let ms := (List.range s).map fun l => Tm.loc (s - 1 - l)
  let body := conjAll (ms.map (fun m => Tm.app (.prim .isInt) m) ++
    [applyN (shift (2 * s) 0 K) (List.zipWith Tm.sub xs ms)])
  let exs := (List.range s).foldl (fun acc _ => Tm.ex .real acc) body
  (List.range s).foldl (fun acc _ => Tm.lam .real .tt acc) exs

/-- The partial derivative of `F` (a function of `n` real variables) in its `j`-th
variable (from 0): `(x₁,…,xₙ) ↦ the d with HasDerivAt (t ↦ F(…,t,…)) d xⱼ`. It is
defined where that derivative exists. -/
def partialFn (n j : Nat) (F : Tm) (dom : Option Tm := none) : Tm :=
  -- under the `n` binders, the description's `d`, and `t`
  let inner := applyN (shift (n + 2) 0 F)
    ((List.range n).map fun i => if i == j then Tm.loc 0 else .loc (2 + (n - 1 - i)))
  let g := Tm.lam .real .tt inner
  -- within the domain of the variable (one-sided at an end point), or on `ℝ`
  let univ := match dom with | some d => shift (n + 1) 0 d | none => Tm.lam .real .tt .tt
  let xj := Tm.loc (1 + (n - 1 - j))
  let body := Tm.app (.app (.app (.app (.prim .hasDerivWithin) g) univ) xj) (.loc 0)
  (List.range n).foldl (fun acc _ => Tm.lam .real .tt acc) (.the .real body)

/-- The partial derivative in its `j`-th variable (from 0) of `F`, a real function of
numbers of which some are elements of an interval type of the vocabulary (`tys`: the
types of its arguments; `ivs`: for each the interval type, or none for a real number).
In a variable of an interval type `[lo,hi]` it is the derivative within the interval
(one-sided at an end point) of `t ↦ F(…,⟨t⟩,…)`, at the number that the element is:
`(x₁,…,xₙ) ↦ the d with HasDerivWithinAt (t ↦ F(…,⟨t⟩,…)) d [lo,hi] xⱼ`. It is defined
where that derivative exists. -/
def partialFnT (tys : List Ty) (ivs : List (Option IntervalType)) (j : Nat) (F : Tm) : Tm :=
  let n := tys.length
  let ivj : Option IntervalType := (ivs.getD j none)
  -- (about the bound variable of a function of a real number)
  let inDom (iv : IntervalType) : Tm := .and (.le (.num iv.lo) (.loc 0)) (.le (.loc 0) (.num iv.hi))
  -- under the `n` binders, the description's `d`, and `t`
  let tArg : Tm := match ivj with
    | some iv => .guard (inDom iv) (.app (.const iv.point) (.loc 0))
    | none => .loc 0
  let inner := applyN (shift (n + 2) 0 F)
    ((List.range n).map fun i => if i == j then tArg else .loc (2 + (n - 1 - i)))
  let g := Tm.lam .real (match ivj with | some iv => inDom iv | none => .tt) inner
  let within := Tm.lam .real .tt (match ivj with | some iv => inDom iv | none => .tt)
  let xj0 := Tm.loc (1 + (n - 1 - j))
  let xj := match ivj with | some iv => Tm.app (.const iv.val) xj0 | none => xj0
  let body := Tm.app (.app (.app (.app (.prim .hasDerivWithin) g) within) xj) (.loc 0)
  tys.reverse.foldl (fun acc t => Tm.lam t .tt acc) (.the .real body)

/-- The partial derivative of `F` in its `j`-th variable at the point `pt`. -/
def partialAt (j : Nat) (F : Tm) (pt : List Tm) (dom : Option Tm := none) : Tm :=
  -- under the description's `d` and `t`
  let inner := applyN (shift 2 0 F) ((List.range pt.length).zip pt |>.map fun (i, p) => if i == j then Tm.loc 0 else shift 2 0 p)
  let g := Tm.lam .real .tt inner
  let univ := match dom with | some d => shift 1 0 d | none => Tm.lam .real .tt .tt
  let xj := shift 1 0 (pt.getD j (.num 0))
  .the .real (.app (.app (.app (.app (.prim .hasDerivWithin) g) univ) xj) (.loc 0))

/-- The Laplacian `\Delta F = ∑ⱼ ∂ⱼ∂ⱼ F` of a function of `n` real variables. -/
def laplacianFn (n : Nat) (F : Tm) : Tm :=
  let terms := (List.range n).map fun j =>
    applyN (shift n 0 (partialFn n j (partialFn n j F))) ((List.range n).map fun i => .loc (n - 1 - i))
  let sum := match terms with
    | t :: ts => ts.foldl (fun acc x => Tm.add acc x) t
    | [] => .num 0
  (List.range n).foldl (fun acc _ => Tm.lam .real .tt acc) sum

/-- The factors of a product, from the left (`\nu\Delta u` is `\nu`, `\Delta`, `u`;
`(u\cdot\nabla)u` is `u`, `\nabla`, `u`). -/
def mulFactors : Nat → MT → List MT
  | 0, m => [m]
  | f + 1, .mul a b => mulFactors f a ++ mulFactors f b
  | _ + 1, m => [m]

/-- The fields named in a formula at the level of functions (not applied to a point:
`\partial_tu+\nabla p=f`), with their descriptions. -/
def fieldsIn (fs : List (Codes × FieldInfo)) : Nat → MT → List (Codes × FieldInfo)
  | 0, _ => []
  | f + 1, m =>
    match m with
    | .id n => match fs.lookup n with | some i => [(n, i)] | none => []
    | .app _ _ => []
    | .add a b | .minus a b | .mul a b => fieldsIn fs f a ++ fieldsIn fs f b
    | .neg a => fieldsIn fs f a
    | _ => []

/-- Fields with a subscript in their name (`P_{\mathrm{per}}`) as identifiers. -/
def fieldIds (fs : List (Codes × FieldInfo)) : Nat → MT → MT
  | 0, m => m
  | f + 1, m =>
    let go := fieldIds fs f
    match m with
    | .sub b i =>
      match symKey m with
      | some k => if (fs.lookup k).isSome then .id k else .sub (go b) (go i)
      | none => .sub (go b) (go i)
    | .sup b e => .sup (go b) (go e)
    | .app g as => .app (go g) (as.map go)
    | .add x y => .add (go x) (go y)
    | .minus x y => .minus (go x) (go y)
    | .mul x y => .mul (go x) (go y)
    | .div x y => .div (go x) (go y)
    | .frac x y => .frac (go x) (go y)
    | .neg x => .neg (go x)
    | .abs x => .abs (go x)
    | .tuple xs => .tuple (xs.map go)
    | .chain x rs => .chain (go x) (rs.map fun (r, y) => (r, go y))
    | .conj xs => .conj (xs.map go)
    | .bound b s => .bound b (go s)
    | .image e v d => .image (go e) v (go d)
    | .int lo hi b v => .int (go lo) (go hi) (go b) v
    | _ => m

/-- Does a formula apply a vector field to a point (`u(x,t)`)? -/
def appliesVector (fs : List (Codes × FieldInfo)) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m =>
    match m with
    | .app (.id n) _ => (fs.lookup n).any (1 < ·.dim)
    | .add a b | .minus a b | .mul a b => appliesVector fs f a || appliesVector fs f b
    | .neg a => appliesVector fs f a
    | _ => false

/-- The sum of a list of real terms (`0` if empty). -/
def sumAll : List Tm → Tm
  | [] => .num 0
  | t :: ts => ts.foldl (fun acc x => .add acc x) t

/-- The number of elements of a set `\{1\le t\le N : φ\}` whose variable has no stated
domain and is not an index is not read: it would count real numbers, and an article
that counts such `t` means integers. -/
def unstatedCount (set : MT) : M Unit := do
  let unstated (v how : Codes) : M Unit :=
    fail E.finding (w!"the number of elements of a set that does not say what $" ++ v ++ w!"$ ranges over: write " ++ how ++
      w!", or state the convention (Throughout, $" ++ v ++ w!"$ denotes an integer.)")
  match set with
  | .setOf (.id v) d _ =>
    if Math.isUnstatedReals d && !(← get).letters.contains v then
      unstated v (w!"$\\{" ++ v ++ w!"\\in\\mathbb{Z} : …\\}$")
  | .setCond pat conds =>
    let members := (expandMem conds).flatMap memberLetters
    let st ← get
    if let some v := (patLetters pat conds).1.find? fun v => !members.contains v && !isIndex st v then
      unstated v (w!"$" ++ v ++ w!"\\in\\mathbb{Z}$ among its conditions")
  | _ => pure ()

/-- `a op b` for functions of points, value by value: `(1-r)\Pi+rM` is the function
`(u,v)\mapsto(1-r)\Pi(u,v)+rM(u,v)`. With `scalar`, one of the two may be a number (a
multiple, a quotient by a number); a sum and a difference are of two functions on the
same points. `none` when neither is such a function. -/
def pointwise (op : Tm → Tm → Tm) (scalar : Bool) (a b : Tm × Ty) : M (Option (Tm × Ty)) := do
  let fa ← pointFn a.2
  let fb ← pointFn b.2
  let found : Option (List Ty × Ty) := match fa, fb with
    | some ta, some tb => if ta == tb then some (ta, a.2) else none
    | some ta, none => if scalar then some (ta, a.2) else none
    | none, some tb => if scalar then some (tb, b.2) else none
    | none, none => none
  match found with
  | none => if fa.isSome || fb.isSome then fail E.type else pure none
  | some (tys, fty) =>
    let n := tys.length
    let valAt (p : Tm × Ty) (isFn : Bool) : M Tm :=
      if isFn then pure (applyN (shift n 0 p.1) ((List.range n).map fun i => .loc (n - 1 - i)))
      else do pure (shift n 0 (← asReal p))
    let x ← valAt a fa.isSome
    let y ← valAt b fb.isSome
    pure (some (tys.foldr (fun t acc => Tm.lam t .tt acc) (op x y), fty))

/-- The interval type with the notation of the field `hilbert` (`L^2`, inner products,
operators), if the article's vocabulary has it. -/
def hilbertIv : M (Option IntervalType) := do
  pure ((← get).vocab.intervals.find? (·.inner1.isSome))

/-- A real function on the interval, as one: a function of real numbers is restricted to the
points of the interval (`e_v(x)` of `x\in\mathbb{R}`, as an element of `L^2`). -/
def asFn1 (iv : IntervalType) (p : Tm × Ty) : Option Tm :=
  if p.2 == Ty.fn iv.ty .real then some p.1
  else if p.2 == Ty.fn .real .real then some (.lam iv.ty .tt (.app (shift 1 0 p.1) (.app (.const iv.val) (.loc 0))))
  else none

/-- `Tg`, `T_Ce_v`, `(Tg)(u)`: an operator (a map of functions of the interval, or of kernels)
applied to a function by juxtaposition, and a function of the interval applied to a point of
it. `none` for other products. -/
def applyOp (a b : Tm × Ty) : M (Option (Tm × Ty)) := do
  let some iv ← hilbertIv | pure none
  let fn1 := Ty.fn iv.ty .real
  let kern := Ty.fn (Ty.fn .real iv.ty) .real
  match a.2 with
  | .fn d r =>
    if (d == fn1 || d == kern) && r == d then
      if b.2 == d then return some (.app a.1 b.1, r)
      if d == fn1 then
        if let some g := asFn1 iv b then return some (.app a.1 g, r)
      pure none
    else if a.2 == fn1 && b.2 == iv.ty then pure (some (.app a.1 b.1, .real))
    else pure none
  | _ => pure none

/-- `m` of `\{1,\dots,m\}` (also `\{1,\ldots,m\}`). -/
def upTo (dom : MT) : Option MT :=
  match dom with
  | .finset [.num 1, .id d, hi] => if d == w!"\\dots" || d == w!"\\ldots" then some hi else none
  -- (the same set as the parser reads it: the integers from `1` to `m`)
  | .setOf (.id v) (.id z) [.chain (.num 1) [(.le, .id v'), (.le, hi)]] =>
    if v == Math.intervalVar && v' == Math.intervalVar && z == w!"\\mathbb{Z}" then some hi else none
  | _ => none

/-- The index `n` of a sequence written by its terms, `(a_n^2)`, `(a_n+b_n)`, `(\sqrt{a_n})`:
an expression of numbers and the terms `a_n` of infinite sequences (`isSeq`). `none` when
the expression is not of that form, `some none` when no such term occurs in it. -/
def seqTermIndex (isSeq : Codes → Bool) : Nat → MT → Option (Option Codes)
  | 0, _ => none
  | f + 1, m =>
    let both (x y : MT) : Option (Option Codes) := do
      let a ← seqTermIndex isSeq f x
      let b ← seqTermIndex isSeq f y
      match a, b with
      | some i, some j => if i == j then some (some i) else none
      | some i, none | none, some i => some (some i)
      | none, none => some none
    match m with
    | .num _ | .id _ => some none
    | .sub (.id k) (.id i) => some (if isSeq k then some i else none)
    | .sub _ _ => some none
    | .sup b e => both b e
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => both x y
    | .neg x | .abs x => seqTermIndex isSeq f x
    -- (`\bigcap_n U_n` binds its index: a set, not a sequence written by its terms)
    | .app (.id op) [.id _, _, _, _] =>
      if op == w!"@bigcap" || op == w!"@bigcup" then some none else none
    | .app (.id _) args => args.foldlM (fun acc a => do
        let r ← seqTermIndex isSeq f a
        match acc, r with
        | some i, some j => if i == j then some (some i) else none
        | some i, none | none, some i => some (some i)
        | none, none => some none) none
    | _ => none

/-- The index of a sequence written by its terms in the scope (`seqTermIndex`), where it is
bound nowhere; not for a single term `(a_n)`, which is the sequence. -/
def seqTermVar (sc : Scope) (m : MT) : M (Option Codes) := do
  let st ← get
  if st.infSeqs.isEmpty then return none
  if let .sub (.id _) (.id _) := m then return none
  let isSeq (k : Codes) : Bool := (lookupLocal sc k).isSome &&
    st.infSeqs.any fun (e, n) => n == k && (e == st.curEnv || st.curProved == some e)
  let some (some i) := seqTermIndex isSeq 40 m | return none
  if (lookupLocal sc i).isSome || (← lookupGlob i).isSome then return none
  pure (some i)

/-- The numbers of the terms of a sequence that begins with the term number `first`, a condition on `.loc 0`. -/
def termNumber (first : Nat) : Tm :=
  let nat : Tm := .app (.prim .isNat) (.loc 0)
  if first == 0 then nat else .and nat (.le (.num first) (.loc 0))

/-- The number of the first term of a sequence written by its terms, `(a_n^2)` (`Compile.subjTerm`): the greatest one of its sequences. -/
def firstOfTerms (sc : Scope) (n : Codes) (m : MT) : M Nat := do
  let st ← get
  let firsts := (MT.valueTerms n 64 m).filterMap fun u => match u with
    | .sub (.id x) _ => if (lookupLocal sc x).isSome then some (st.firstIndex x) else none
    | _ => none
  pure (firsts.foldl max 0)

/-- A sequence written by its terms, as `Compile.subjTerm` makes it: the number of its first term. -/
def writtenByTerms (t : Tm) : Option Nat := match t with
  | .lam .real .tt (.cases c _ (.num 0)) => match c with
    | .app (.prim .isNat) (.loc 0) => some 0
    | .and (.app (.prim .isNat) (.loc 0)) (.le (.num k) (.loc 0)) => some k
    | _ => none
  | _ => none

/-- The relations that say something of the terms themselves, not of a sequence as a whole (`a_n\to a`, `a_n\sim b_n`). -/
def aboutTerms (r : Rel) : Bool := match r with
  | .eq | .ne | .lt | .le | .gt | .ge | .mem | .nmem | .subset | .supset | .psubset | .psupset | .dvd | .ndvd | .equiv => true
  | _ => false

/-- A letter that nothing introduces is a number where a formula has it as one. As a side of an equation with a matrix, a vector, a complex number, a set
or an element (`$AB=I$`, `$x=c$` for a vector `x`), and in a set of such objects (`$u\in\mathbb{R}^3$`), it is not defined. -/
def loneNumbers (sides : List MT) (rels : List Rel) (tys : List Ty) : M Unit := do
  let st ← get
  if st.numbersMade.isEmpty then return
  let made (m : MT) (t : Ty) : Option Codes := match m with
    | .id v => if t == .real && (st.numbersMade.any fun (e, k) => k == v && (e == st.curEnv || st.curProved == some e)) then some v else none
    | _ => none
  let ss := sides.zip tys
  for (((a, s), (b, t)), r) in (ss.zip (ss.drop 1)).zip rels do
    if r == .mem || r == .nmem then
      if let (some v, .fn e .prop) := (made a s, t) then
        if e != .real && (← intervalOf e).isNone then fail E.undefined v
      continue
    let other : Option (Codes × Ty) := match made a s, made b t with
      | some v, none => some (v, t)
      | none, some v => some (v, s)
      | _, _ => none
    match other with
    | some (v, .base _) | some (v, .tcon _) | some (v, .tapp _ _) | some (v, .tvar _) | some (v, .fn _ .prop) => fail E.undefined v
    | _ => pure ()

/-- The terms `a_n` of a side of a relation, as pairs `(a, n)`, of which it uses the values: not those in a limit, a supremum or a set, which are
about the sequence as a whole. -/
def openTerms : Nat → MT → List (Codes × Codes)
  | 0, _ => []
  | f + 1, m => match m with
    | .sub (.id x) (.id n) => [(x, n)]
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .sup x y => openTerms f x ++ openTerms f y
    | .neg x | .abs x => openTerms f x
    | .minm xs | .maxm xs => if xs.length < 2 then [] else xs.flatMap (openTerms f)
    | .app (.id h) xs => if h.head? == some 64 then [] else xs.flatMap (openTerms f)
    | _ => []

/-- A term `a_n` in a relation, of a sequence or a family of the text, whose index nothing binds: the sentence does not say for which `n` it holds. -/
def openTerm (sc : Scope) (sides : List MT) : M (Option (Codes × Codes)) := do
  let st ← get
  if st.infSeqs.isEmpty && st.families.isEmpty then return none
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  let own (x : Codes) : Bool := (lookupLocal sc x).isSome &&
    (st.infSeqs.any (fun (e, k) => k == x && here e) || st.families.any fun (e, k, _, _) => k == x && here e)
  for (x, n) in sides.flatMap (openTerms 32) do
    if own x && (lookupLocal sc n).isNone && (lookupLocal sc (x ++ [95] ++ n)).isNone then
      if (← lookupGlob n).isNone then return some (x, n)
  pure none

/-- The finding about such a term. -/
def openTermText (x n : Codes) : Codes :=
  let v := w!"$" ++ n ++ w!"$"
  w!"nothing says for which " ++ v ++ w!" the statement about $" ++ x ++ w!"_" ++ n ++ w!"$ holds: write for all " ++ v ++ w!", for some " ++ v ++
    w!", or introduce " ++ v ++ w!" before (Let $" ++ n ++ w!"\\ge1$ be an integer.)"

/-- Whether the letter `n` of a sequence names also a number that the result defines (`let $a=\lim_{n\to\infty}a_n$`). -/
def definedBeside (sc : Scope) (n : Codes) : M Bool := do
  let some (i, g) ← lookupGlob n | return false
  if !((← get).locals.any (·.1 == i)) then return false
  let (_, ty, _) ← withImplicit sc i g
  pure (ty == .real)

/-- Whether the limit `l` of a sequence is a letter that is only the name of a sequence here (`a_n\to a`, `\lim_{n\to\infty}a_n=a`, with no
number `a`): a number that nothing defines, bound where the sentence binds such letters. -/
def limitOfOwnLetter (sc : Scope) (l : MT) : M Bool := do
  let .id n := l | return false
  let st ← get
  if !(st.infSeqs.any fun (e, k) => k == n && (e == st.curEnv || st.curProved == some e)) then return false
  if (lookupLocalTy (· == .real) sc n).isSome || (← definedBeside sc n) then return false
  pure (match lookupLocal sc n with | some (_, .fn _ _) => true | _ => false)

/-- `x\in e` for an object `e` that is no set and has elements in the words of the vocabulary, `element of
$e$` (an unordered pair, `v\in e` for an edge `e`; a multiset): what these words say of `x`. `none` for an
object without such words. -/
def elementOf (e : Tm) (t : Ty) (x : Tm × Ty) : M (Option Tm) := do
  if (match t with | .tapp _ _ => false | _ => true) then return none
  let rel := (← get).vocab.nouns.findSome? fun n => match n.arg, n.pred with
    | some (_, t', r), .lam _ .tt .tt => if t' == t && n.sing == [.w w!"element"] then some (n.ty, r) else none
    | _, _ => none
  let some (a, r) := rel | return none
  pure (some (betaAll r [e, ← coerce x.1 x.2 a]))

/-- The value at the outcome `ω` (`@omega`) of each random variable of a formula: the
variables `rvs` and the terms `X_i` of the sequences `seqs` of random variables, as
`@at(X, ω)`, so that the formula is a real number (or a condition) about the outcome. -/
def atOmega (rvs seqs : List Codes) : Nat → MT → MT
  | 0, m => m
  | f + 1, m =>
    let go := atOmega rvs seqs f
    let at_ (x : MT) : MT := .app (.id w!"@at") [x, .id w!"@omega"]
    -- (an expectation, a variance or a probability inside is a number: `|X-\mathbb{E}X|`)
    let whole := [w!"E", w!"\\mathbb{E}", w!"\\operatorname{E}", w!"\\mathrm{E}", w!"@expect", w!"P", w!"\\mathbb{P}",
      w!"\\Pr", w!"\\operatorname{P}", w!"\\mathrm{P}", w!"@prob", w!"Var", w!"var", w!"\\mathbb{V}", w!"\\operatorname{Var}",
      w!"\\mathrm{Var}", w!"Cov", w!"cov", w!"\\operatorname{Cov}", w!"\\mathrm{Cov}", w!"@rexp"]
    let kept : Bool := match m with
      | .app (.id n) _ | .mul (.id n) _ => whole.contains n
      | _ => false
    if kept then m else
    match m with
    | .id n => if rvs.contains n then at_ m else m
    | .sub (.id n) i => if seqs.contains n then at_ m else .sub (.id n) (go i)
    | .sub b i => .sub (go b) (go i)
    | .sup b e => .sup (go b) (go e)
    | .app g as => .app g (as.map go)
    | .add x y => .add (go x) (go y)
    | .minus x y => .minus (go x) (go y)
    | .mul x y => .mul (go x) (go y)
    | .div x y => .div (go x) (go y)
    | .frac x y => .frac (go x) (go y)
    | .neg x => .neg (go x)
    | .abs x => .abs (go x)
    | .minm xs => .minm (xs.map go)
    | .maxm xs => .maxm (xs.map go)
    | .tuple xs => .tuple (xs.map go)
    | .chain x rs => .chain (go x) (rs.map fun (r, y) => (r, go y))
    | .conj xs => .conj (xs.map go)
    | .land x y => .land (go x) (go y)
    | .lor x y => .lor (go x) (go y)
    | .limp x y => .limp (go x) (go y)
    | .liff x y => .liff (go x) (go y)
    | .lnot x => .lnot (go x)
    | .bigop s v lo hi b => .bigop s v (go lo) (go hi) (go b)
    | _ => m

/-! The notation of the fields that is read apart from `term`, which they call through `T` (`term` with the fuel of the caller): `opTerm` and `probTerm`. -/

/-- A formula that is a proposition, read by `T`. -/
def propOfWith (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (x : MT) : M Tm := do
  let (p, t) ← T sc pf x
  if t == .prop then pure p else fail E.type

/-- The notation of the field `hilbert`: `L^2` and `L^2_0`, `\langle f,g\rangle`, `\lVert f\rVert` of
a function of the interval or of a kernel, `\lVert T|_{A}\rVert`, `T^{\otimes m}`, the sum over the
subsets of `\{1,\dots,m\}`, and the Hoeffding components `F_S`, `F_\emptyset`, `F_{\{1,2\}}` of a
kernel `F`. `none` for any other formula, or without the field. -/
def opTerm (T : Scope → PF → MT → M (Tm × Ty)) : Nat → Scope → PF → MT → M (Option (Tm × Ty))
  | 0, _, _, _ => pure none
  | f + 1, sc, pf, m => do
    -- `\lVert x\rVert` and `\langle x,y\rangle` of elements of a type of the vocabulary that
    -- has them as methods (vectors): the type's norm and inner product
    let own? (xs : List MT) (key : Codes) : M (Option (Tm × Ty)) := do
      let st0 ← get
      let r ← tryCatch (do
          let ts ← xs.mapM (T sc pf)
          match ts with
          | (a, t) :: rest =>
            if (← ownTy t) && rest.all (·.2 == t) && (← method t (.fn key)).isSome then
              pure (some (← callMethod t (.fn key) (a :: rest.map (·.1))))
            else pure none
          | [] => pure none) (fun _ => pure none)
      if r.isNone then set st0
      pure r
    -- `X\sim F` for an element of a type of the vocabulary that has the method `@sim`
    -- (a random vector and its distribution function)
    if let .chain x [(.sim, d)] := m then
      let st0 ← get
      let r ← tryCatch (do
          let (xt, xty) ← T sc pf x
          let V := (← get).vocab
          match V.methods.find? fun md => md.ty == xty && md.op == .fn w!"@sim" with
          | some md =>
            match (V.const? md.const).getD .prop with
            | .fn _ (.fn want _) =>
              let (dt, dty) ← T sc pf d
              pure (some (Tm.app (.app (.const md.const) xt) (← coerce dt dty want), Ty.prop))
            | _ => pure none
          | none => pure none) (fun _ => pure none)
      if r.isNone then set st0
      if let some r := r then return some r
    -- `x^\top y` of two elements of a type with an inner product (vectors): `\langle x,y\rangle`
    if let .mul (.sup x (.id tp)) y := m then
      if [w!"T", w!"\\top", w!"\\intercal", w!"\\mathsf{T}", w!"\\mathrm{T}", w!"\\mathsf T"].contains tp then
        if let some r ← own? [x, y] w!"@inner" then return some r
    -- (`\mathbb{E}X` without brackets)
    if let .mul (.id n) x := m then
      if [w!"\\mathbb{E}", w!"\\operatorname{E}", w!"\\mathrm{E}"].contains n && (lookupLocal sc n).isNone && (← lookupGlob n).isNone then
        if let some r ← own? [x] w!"@expect" then return some r
    match m with
    | .app (.id n) [x] =>
      if n == w!"@norm" then
        if let some r ← own? [x] w!"@norm" then
          -- (the norm of `\mathbb{R}^n`, not that of a normed space of the article)
          let V := (← get).vocab
          let fixed : Bool := match r.1 with
            | .app (.const c) _ => V.methods.any fun md => md.const == c && (match md.ty with | .base _ => true | _ => false)
            | _ => false
          if fixed then usualSign markNorm w!"the usual norm of vectors"
          return some r
      -- `\mathbb{E}[X]`, `\operatorname{Cov}(X)` of an element of a type that has them as methods
      -- (a random vector: its mean vector and its covariance matrix)
      if (lookupLocal sc n).isNone && (← lookupGlob n).isNone then
        if [w!"E", w!"\\mathbb{E}", w!"\\operatorname{E}", w!"\\mathrm{E}", w!"@expect", w!"@rexp"].contains n then
          if let some r ← own? [x] w!"@expect" then return some r
        if [w!"Cov", w!"cov", w!"\\operatorname{Cov}", w!"\\mathrm{Cov}"].contains n then
          if let some r ← own? [x] w!"@cov" then return some r
      -- `\angle A` of a vertex of a triangle: the angle of the triangle there
      if let .id v := x then
        if n == w!"\\angle" && (lookupLocal sc n).isNone && (← lookupGlob n).isNone then
          let st ← get
          let tri := st.triangles.find? fun (e, vs) => vs.contains v && (e == st.curEnv || st.curProved == some e)
          let some (_, vs) := tri | fail E.finding w!"`\\angle A` with one letter is the angle at a vertex of a triangle bound by `Let $ABC$ be a triangle.`; otherwise write `\\angle BAC`"
          let others := vs.filter (· != v)
          let [p, q] := others | fail E.unsupported
          let (pa, t) ← T sc pf (.id v)
          let (pp, _) ← T sc pf (.id p)
          let (pq, _) ← T sc pf (.id q)
          return some (← callMethod t (.fn w!"\\angle") [pa, pp, pq])
    | .app (.id n) [x, y] =>
      if n == w!"@inner" then if let some r ← own? [x, y] w!"@inner" then return some r
      -- (two random vectors: identically distributed, `X\stackrel{d}{=}Y`, and independent)
      if n == w!"@identdist" || n == w!"@indep" then if let some r ← own? [x, y] n then return some r
      -- `$S$ contains $x$`: `x\in S` of an element, `x\subseteq S` of a set of the same
      -- elements (the types decide)
      if n == w!"@contains" then
        let st0 ← get
        if let some r ← tryCatch (some <$> T sc pf (.chain y [(.mem, x)])) (fun _ => pure none) then
          if r.2 == .prop then return some r
        set st0
        if let some r ← tryCatch (some <$> T sc pf (.chain y [(.subset, x)])) (fun e => if e.code == E.stop then throw e else pure none) then
          if r.2 == .prop then return some r
        set st0
        fail E.type
    | .app (.id n) [x, y, z] =>
      if n == w!"@collinear" then if let some r ← own? [x, y, z] w!"@collinear" then return some r
      -- `Let $ABC$ be a triangle.`: three points that are not collinear, the vertices of a
      -- triangle (for `\angle A`)
      if n == w!"@triangle" then
        if let some (p, t) ← own? [x, y, z] w!"@collinear" then
          if let (.id a, .id b, .id c) := (x, y, z) then
            modify fun st => { st with triangles := (st.curEnv, [a, b, c]) :: st.triangles }
          return some (.not p, t)
    | _ => pure ()
    let some iv ← hilbertIv | pure none
    let fn1 := Ty.fn iv.ty .real
    let seqT := Ty.fn .real iv.ty
    let kern := Ty.fn seqT .real
    let rset := Ty.fn .real .prop
    let free (n : Codes) : M Bool := do
      pure ((lookupLocal sc n).isNone && (← lookupGlob n).isNone)
    -- a formula elaborated tentatively: the state is kept only if it is read
    let try? (x : MT) : M (Option (Tm × Ty)) := do
      let st0 ← get
      tryCatch (do let r ← T sc pf x; pure (some r)) (fun _ => do set st0; pure none)
    let c (k : Option Nat) : M Nat := liftO k E.unsupported
    let kernelOf (t : Tm) : M Tm := do pure (.app (.const (← c iv.isKernel)) t)
    match m with
    -- `\{1,\dots,m\}`: the integers from `1` to `m`
    | .finset [.num 1, .id d, hi] =>
      if d != w!"\\dots" && d != w!"\\ldots" then return none
      let h ← asReal (← T sc pf hi)
      pure (some (.lam .real .tt (.and (.app (.prim .isInt) (.loc 0))
        (.and (.le (.num 1) (.loc 0)) (.le (.loc 0) (shift 1 0 h)))), rset))
    -- `L^2`, `L^2_0`: the classes of square-integrable functions on the interval
    | .sup (.id [76]) (.num 2) =>
      if !(← free [76]) then return none
      pure (some (.const (← c iv.memL2), Ty.fn fn1 .prop))
    | .sub (.sup (.id [76]) (.num 2)) (.num 0) | .sup (.sub (.id [76]) (.num 0)) (.num 2) | .sup (.id [76, 95, 48]) (.num 2) =>
      if !(← free [76]) then return none
      pure (some (.const (← c iv.memL20), Ty.fn fn1 .prop))
    -- `\sum_{S\subseteq\{1,\dots,m\}} e`
    | .app (.id n) [dom, .mapsto (.id v) body] =>
      if n != w!"@sumsub" then return none
      let some hi := upTo dom | fail E.finding w!"a sum over sets is over the subsets of $\\{1,\\dots,m\\}$"
      let kt ← asReal (← T sc pf hi)
      -- the summand, for a subset `v` of `\{1,…,m\}` (the sum binds its own `v`)
      let b ← asReal (← T ((v, rset) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body)
      -- (the summand is asked to be defined only at the subsets of `\{1,…,m\}`)
      let dom : Tm := .all .real (.imp (.app (.loc 1) (.loc 0))
        (conjAll [.app (.prim .isInt) (.loc 0), Tm.le (.num 1) (.loc 0), Tm.le (.loc 0) (shift 2 0 kt)]))
      pure (some (.guard (.app (.prim .isNat) kt) (.app (.app (.const (← c iv.subsetSum)) kt) (.lam rset dom b)), .real))
    -- `\langle f,g\rangle`
    | .app (.id n) [x, y] =>
      if n != w!"@inner" then return none
      let a ← T sc pf x
      let b ← T sc pf y
      match asFn1 iv a, asFn1 iv b with
      | some ta, some tb =>
        let l2 ← c iv.memL2
        pure (some (.guard (.and (.app (.const l2) ta) (.app (.const l2) tb))
          (.app (.app (.const (← c iv.inner1)) ta) tb), .real))
      | _, _ =>
        if a.2 == kern && b.2 == kern then
          pure (some (.guard (.and (← kernelOf a.1) (← kernelOf b.1))
            (.app (.app (.const (← c iv.innerSeq)) a.1) b.1), .real))
        else fail E.type
    | .app (.id n) [x] =>
      -- the subsets of a set of numbers (the domain of `S\subseteq A`)
      if n == w!"@subsets" then
        let (at_, aty) ← T sc pf x
        if aty != rset then fail E.type
        return some (.lam rset .tt (.all .real (.imp (.app (.loc 1) (.loc 0)) (.app (shift 2 0 at_) (.loc 0)))),
          Ty.fn rset .prop)
      -- (the proper subsets: the domain of `S\subsetneq A`)
      if n == w!"@psubsets" then
        let (at_, aty) ← T sc pf x
        if aty != rset then fail E.type
        return some (.lam rset .tt (.and (.all .real (.imp (.app (.loc 1) (.loc 0)) (.app (shift 2 0 at_) (.loc 0))))
          (.not (.eq (.loc 0) (shift 1 0 at_)))), Ty.fn rset .prop)
      -- `\lVert f\rVert`, `\lVert T|_{A}\rVert`
      if n != w!"@norm" then return none
      match x with
      | .app (.id r) [op, dom] =>
        if r != w!"@restrict" then return none
        let (t, ty) ← T sc pf op
        let (d, dty) ← T sc pf dom
        if ty == Ty.fn fn1 fn1 && dty == Ty.fn fn1 .prop then
          pure (some (.app (.app (.const (← c iv.opNorm1)) t) d, .real))
        else if ty == Ty.fn kern kern && dty == Ty.fn kern .prop then
          pure (some (.app (.app (.const (← c iv.opNormSeq)) t) d, .real))
        else fail E.type
      | _ =>
        let some a ← try? x | return none
        match asFn1 iv a with
        | some ta =>
          pure (some (.guard (.app (.const (← c iv.memL2)) ta) (.app (.const (← c iv.norm1)) ta), .real))
        | none =>
          if a.2 == kern then
            pure (some (.guard (← kernelOf a.1) (.app (.const (← c iv.normSeq)) a.1), .real))
          else return none
    -- `T^{\otimes m}`
    | .sup op (.app (.id n) [k]) =>
      if n != w!"@otimes" then return none
      let (t, ty) ← T sc pf op
      if ty != Ty.fn fn1 fn1 then fail E.type
      let kt ← asReal (← T sc pf k)
      pure (some (.guard (.app (.prim .isNat) kt) (.app (.app (.const (← c iv.tensor)) t) kt), Ty.fn kern kern))
    -- `T^k`: a power of an operator on functions of the interval
    | .sup op k => do
      let st0 ← get
      let some (t, ty) ← try? op | return none
      if ty != Ty.fn fn1 fn1 then set st0; return none
      let kt ← asReal (← T sc pf k)
      pure (some (.guard (.app (.prim .isNat) kt) (.app (.app (.const (← c iv.opPow)) t) kt), Ty.fn fn1 fn1))
    -- `F_S(x)`: a component applied to a sequence
    | .app (.sub (.id k) i) args => do
      let some (h, hty) ← opTerm T f sc pf (.sub (.id k) i) | return none
      let as ← args.mapM (T sc pf)
      pure (some (← applyAll h hty [] as))
    -- `F_S`: the component of a kernel `F` for a set `S` of indices
    | .sub (.id k) i => do
      match lookupLocal sc k with
      | some (_, ty) => if ty != kern then return none
      | none => match ← lookupGlob k with
        | some (_, g) => if g.ty != kern then return none
        | none => return none
      let st? : Option Tm ← match i with
        | .id e =>
          if e == w!"\\emptyset" then pure (some (.lam .real .tt (.not .tt))) else
          match ← try? i with
          | some (t, ty) => pure (if ty == rset then some t else none)
          | none => pure none
        | .finset xs => do
          let es ← xs.mapM fun e => do
            let (t, ty) ← T sc pf e
            coerce t ty .real
          match es with
          | [] => pure none
          | e :: rest => pure (some (.lam .real .tt (rest.foldl (fun acc t => .or acc (.eq (.loc 0) (shift 1 0 t)))
              (.eq (.loc 0) (shift 1 0 e)))))
        | _ => pure none
      let some st := st? | return none
      let (t, _) ← T sc pf (.id k)
      pure (some (.app (.app (.const (← c iv.hoeff)) t) st, kern))
    | _ => pure none

/-- The notation of the field `randomvariables`: `\mathbb{E}[e]`, `P(φ)`, `P(A\mid B)`,
`\operatorname{Var}(e)`, `\operatorname{Cov}(e,f)` and the collective conditions of
independence and identical distribution. `none` for any other formula, or without the
field. -/
def probTerm (T : Scope → PF → MT → M (Tm × Ty)) : Nat → Scope → PF → MT → M (Option (Tm × Ty))
  | 0, _, _, _ => pure none
  | g + 1, sc, pf, m => do
    let st0 ← get
    let some meth := st0.vocab.methods.find? (·.op == .fn w!"@at") | return none
    let rv := meth.ty
    let ev := meth.const
    -- (not the function `E` of `There is $a>0$ such that the function $E(x)=ax^2$ is convex.` in a later `$E(0)=0$`)
    let free (n : Codes) : M Bool := do pure ((lookupLocal sc n).isNone && (← lookupGlob n).isNone && !st0.ofExisting n)
    let expNames := [w!"E", w!"\\mathbb{E}", w!"\\operatorname{E}", w!"\\mathrm{E}", w!"@expect"]
    let probNames := [w!"P", w!"\\mathbb{P}", w!"\\Pr", w!"\\operatorname{P}", w!"\\mathrm{P}", w!"@prob"]
    let varNames := [w!"Var", w!"var", w!"\\mathbb{V}", w!"\\operatorname{Var}", w!"\\mathrm{Var}"]
    let covNames := [w!"Cov", w!"cov", w!"\\operatorname{Cov}", w!"\\mathrm{Cov}"]
    let isName (ns : List Codes) (n : Codes) : M Bool := do
      if !ns.contains n then return false
      if n.head? == some 64 then return true
      free n
    let rvNames := sc.filterMap fun (n, t) => if t == rv then some n else none
    let seqNames := sc.filterMap fun (n, t) => if t == .fn .real rv then some n else none
    let sc1 : Scope := (w!"@omega", .real) :: sc
    let pf1 : PF := pf.map fun (s, t) => (shift 1 0 s, t)
    -- the real function of the outcome that `e` is
    let pw (e : MT) : M Tm := do
      let r ← T sc1 pf1 (atOmega rvNames seqNames 64 e)
      pure (.lam .real .tt (← asReal r))
    -- the set of the outcomes where the condition (or the event) `e` holds
    let pwSet (e : MT) : M Tm := do
      let stE ← get
      tryCatch (do
          let (p, t) ← T sc1 pf1 (atOmega rvNames seqNames 64 e)
          if t != .prop then fail E.type
          pure (Tm.lam .real .tt p)) fun _ => do
        set stE
        let (a, t) ← T sc pf e
        if t != .fn .real .prop then fail E.type
        pure a
    let omega : Tm := .lam .real .tt (.and (.le (.num 0) (.loc 0)) (.le (.loc 0) (.num 1)))
    let integ (fn : Tm) : Tm := .app (.app (.prim .integrableOn) fn) omega
    let expect (fn : Tm) : Tm := .guard (integ fn) (.app (.app (.prim .integralOn) omega) fn)
    let prob (set : Tm) : Tm :=
      .app (.app (.prim .integralOn) (.lam .real .tt (.and (.app omega (.loc 0)) (.app (shift 1 0 set) (.loc 0)))))
        (.lam .real .tt (.num 1))
    let condProb (a b : MT) : M Tm := do
      let sa ← pwSet a
      let sb ← pwSet b
      let both : Tm := .lam .real .tt (.and (.app (shift 1 0 sa) (.loc 0)) (.app (shift 1 0 sb) (.loc 0)))
      pure (.guard (.lt (.num 0) (prob sb)) (.div (prob both) (prob sb)))
    -- (the collective conditions first: any number of arguments)
    let collective : Bool := match m with
      | .app (.id n) _ => [w!"@indep", w!"@identdist", w!"@indepseq", w!"@identdistseq"].contains n
      | _ => false
    -- `\mathbb{E}[X^2]<\infty`, `\operatorname{Var}(X)<\infty`: integrable
    if let .chain (.app (.id n) [e]) [(.lt, .id inf)] := m then
      if inf == w!"\\infty" then
        if (← isName expNames n) || (n == w!"@rexp" && !(match st0.randomPair with | some (_, _, some _, _, _, _) => true | _ => false)) then return some (integ (← pw e), .prop)
        if ← isName varNames n then return some (integ (← pw (.sup e (.num 2))), .prop)
    -- `X\sim N(\mu,\sigma^2)`, `X\sim\mathrm{Poi}(\lambda)`, `X\sim\mathrm{Bin}(n,p)`,
    -- `X\sim\mathcal{U}[a,b]`: the modifier of the vocabulary for that distribution
    if let .chain x [(.sim, d)] := m then
      let strip (k : Codes) : Codes :=
        let pre := [w!"\\mathrm{", w!"\\operatorname{", w!"\\mathcal{", w!"\\mathbb{", w!"\\text{", w!"\\textrm{", w!"\\mathsf{"]
        match pre.find? (fun p => p.isPrefixOf k) with
        | some p => (k.drop p.length).dropLast
        | none => k
      let (hd, args) : MT × List MT := match d with
        | .app h [.tuple xs] => (h, xs)
        | .app h [.interval a b] => (h, [a, b])
        | .app h xs => (h, xs)
        | .mul h (.interval a b) => (h, [a, b])
        | .mul h (.tuple xs) => (h, xs)
        | h => (h, [])
      let some k := symKey hd | fail E.unsupported
      let k := strip k
      let kinds : List (List Codes × List Codes) := [
        ([w!"N", w!"Normal", w!"Gauss", w!"Gaussian"], [w!"normally", w!"distributed", w!"with", w!"mean", w!"and", w!"variance"]),
        ([w!"Poi", w!"Pois", w!"Poisson", w!"Po"], [w!"Poisson", w!"distributed", w!"with", w!"parameter"]),
        ([w!"Bin", w!"Binom", w!"Binomial", w!"B"], [w!"binomially", w!"distributed", w!"with", w!"parameters", w!"and"]),
        ([w!"Ber", w!"Bern", w!"Bernoulli"], [w!"Bernoulli", w!"distributed", w!"with", w!"parameter"]),
        ([w!"Exp", w!"Expo", w!"Exponential"], [w!"exponentially", w!"distributed", w!"with", w!"rate"]),
        ([w!"U", w!"Unif", w!"Uniform"], [w!"uniformly", w!"distributed", w!"on"])]
      let some (_, words) := kinds.find? (·.1.contains k)
        | fail E.finding (w!"the distribution " ++ k ++ w!" after \\sim is not one the vocabulary knows (N, Poi, Bin, Ber, Exp, U)")
      let words0 (p : Phrase) : List Codes := p.filterMap fun i => match i with | .w w => some w | _ => none
      let some md := st0.vocab.mods.find? (fun md => md.ty == rv && words0 md.phrase == words) | fail E.unsupported
      let (xt, xty) ← T sc pf x
      if xty != rv then fail E.type
      let ats ← args.mapM fun a => do asReal (← T sc pf a)
      let slots := md.phrase.foldl (fun n i => match i with | .v => n + 1 | .f segs => n + segs.length - 1 | _ => n) 0
      if ats.length != slots then fail E.type
      -- (and a random variable, as the noun says)
      let law := betaAll md.pred (ats ++ [xt])
      match st0.vocab.nouns.find? (·.ty == rv) with
      | some nn => return some (.and (betaAll nn.pred [xt]) law, .prop)
      | none => return some (law, .prop)
    if !collective then
      match m with
      | .app (.id n) [x, w] =>
        if n == w!"@at" then
          let (xt, xty) ← T sc pf x
          if xty != rv then fail E.type
          let wt ← asReal (← T sc pf w)
          return some (.app (.app (.const ev) xt) wt, .real)
        if ← isName covNames n then
          let a ← pw x
          let b ← pw w
          let ab ← pw (.mul x w)
          return some (.guard (.and (integ a) (.and (integ b) (integ ab)))
            (.sub (.app (.app (.prim .integralOn) omega) ab)
              (.mul (.app (.app (.prim .integralOn) omega) a) (.app (.app (.prim .integralOn) omega) b))), .real)
        pure ()
      | .app (.id n) [e] =>
        if (← isName expNames n) || (n == w!"@rexp" && !(match st0.randomPair with | some (_, _, some _, _, _, _) => true | _ => false)) then
          return some (expect (← pw e), .real)
        if ← isName probNames n then
          -- (`P(A\mid B)`, `P(X>s+t\mid X>s)`: the bar splits the chain into two conditions)
          match e with
          | .chain x rs =>
            match rs.findIdx? (·.1 == .dvd) with
            | some i =>
              let before := rs.take i
              let some (_, z) := rs[i]? | return none
              let after := rs.drop (i + 1)
              let a : MT := if before.isEmpty then x else .chain x before
              let b : MT := if after.isEmpty then z else .chain z after
              return some (← condProb a b, .real)
            | none => return some (prob (← pwSet e), .real)
          | _ => return some (prob (← pwSet e), .real)
        if ← isName varNames n then
          let fn ← pw e
          let fn2 ← pw (.sup e (.num 2))
          return some (.guard (integ fn2) (.sub (.app (.app (.prim .integralOn) omega) fn2)
            (.mul (.app (.app (.prim .integralOn) omega) fn) (.app (.app (.prim .integralOn) omega) fn))), .real)
        pure ()
      | _ => pure ()
    match m with
    | .app (.id n) xs =>
      -- `@indep(X, Y, …)`: the joint distribution function is the product of theirs
      if n == w!"@indep" && xs.length ≥ 2 then
        let ts := (List.range xs.length).map fun k => w!"@t" ++ (Nat.toDigits 10 k).map Char.toNat
        let le (x : MT) (t : Codes) : MT := .chain x [(.le, .id t)]
        let conds := (xs.zip ts).map fun (x, t) => le x t
        let joint := conds.drop 1 |>.foldl (fun acc c => MT.land acc c) conds.head!
        let prod := (conds.map fun c => MT.app (.id w!"@prob") [c])
        let rhs := prod.drop 1 |>.foldl (fun acc p => MT.mul acc p) prod.head!
        let body : MT := .chain (.app (.id w!"@prob") [joint]) [(.eq, rhs)]
        let p ← propOfWith T sc pf (.quant true ts (.id w!"\\mathbb{R}") body)
        return some (p, .prop)
      -- `@identdist(X, Y, …)`: the same distribution function
      if n == w!"@identdist" && xs.length ≥ 2 then
        let t := w!"@t"
        let x0 := xs.head!
        let eqs := (xs.drop 1).map fun x =>
          MT.chain (.app (.id w!"@prob") [.chain x [(.le, .id t)]]) [(.eq, .app (.id w!"@prob") [.chain x0 [(.le, .id t)]])]
        let body := eqs.drop 1 |>.foldl (fun acc c => MT.land acc c) eqs.head!
        let p ← propOfWith T sc pf (.quant true [t] (.id w!"\\mathbb{R}") body)
        return some (p, .prop)
      -- `@indepseq(X, lo, hi)`: the terms `X_lo, …, X_hi` are independent;
      -- `@identdistseq(X, lo, hi)`: they have the distribution function of `X_lo`
      if (n == w!"@indepseq" || n == w!"@identdistseq") && xs.length == 3 then
        let [x, lo, hi] := xs | return none
        let (xt, xty) ← T sc pf x
        if xty != .fn .real rv then fail E.type
        let l ← asReal (← T sc pf lo)
        let h ← asReal (← T sc pf hi)
        let range (i : Tm) (k : Nat) : Tm := .and (.app (.prim .isInt) i) (.and (.le (shift k 0 l) i) (.le i (shift k 0 h)))
        -- (in a scope of `k` more binders: `X_i(ω)`)
        let at_ (k : Nat) (i w : Tm) : Tm := .app (.app (.const ev) (.app (shift k 0 xt) i)) w
        if n == w!"@indepseq" then
          -- ∀ t, P(∀ i, X_i ≤ t_i) = ∏_i P(X_i ≤ t_i)
          -- (scope: t; inside the set: ω, t; inside ∀ i: i, ω, t)
          let joint : Tm := .lam .real .tt (.all .real (.imp (range (.loc 0) 3)
            (.le (at_ 3 (.loc 0) (.loc 1)) (.app (.loc 2) (.loc 0)))))
          let one : Tm := .lam .real .tt (prob (.lam .real .tt (.le (at_ 3 (.loc 1) (.loc 0)) (.app (.loc 2) (.loc 1)))))
          let fp : Tm := .app (.app (.app (.prim .finProd) (shift 1 0 l)) (shift 1 0 h)) one
          return some (.all (.fn .real .real) (.eq (prob joint) fp), .prop)
        else
          -- ∀ i, ∀ t, P(X_i ≤ t) = P(X_lo ≤ t) (scope: t, i)
          let pi : Tm := prob (.lam .real .tt (.le (at_ 3 (.loc 2) (.loc 0)) (.loc 1)))
          let p0 : Tm := prob (.lam .real .tt (.le (at_ 3 (shift 3 0 l) (.loc 0)) (.loc 1)))
          return some (.all .real (.imp (range (.loc 0) 1) (.all .real (.eq pi p0))), .prop)
      return none
    | .mul (.id n) x =>
      -- `\mathbb{E}X`
      if (← isName expNames n) && n.head? != some 64 then return some (expect (← pw x), .real)
      -- `\operatorname{Var}X`: as `\operatorname{Var}(X)`
      if (← isName varNames n) && n.head? != some 64 then return ← probTerm T g sc pf (.app (.id n) [x])
      return none
    | _ => return none

/-- The letters that stand alone in the terms of sums, products and quotients: `x` in `2x+1`, not in `x_1` or `f(x)`. -/
def aloneIn : Nat → MT → List Codes
  | f + 1, m => match m with
    | .id n => [n]
    | .add x y => aloneIn f x ++ aloneIn f y
    | .minus x y => aloneIn f x ++ aloneIn f y
    | .mul x y => aloneIn f x ++ aloneIn f y
    | .div x y => aloneIn f x ++ aloneIn f y
    | .frac x y => aloneIn f x ++ aloneIn f y
    | .neg x => aloneIn f x
    | _ => []
  | 0, _ => []

/-- The notation of a product of two types that the scope has bound (`productIn`), read by
`T`: `$A\times B$` of two sets, or of the types themselves, as the set of the pairs with
the first component in `A` and the second in `B`; `$(a,b)$` as the pair; `$p_1$`, `$p_2$` of
a variable for a pair as its components. `none` for any other formula. -/
def productTerm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option (Tm × Ty)) := do
  -- (an operation symbol of the article, `Math.opSyms`: two in a row without parentheses, and
  -- a symbol that the article gives no meaning)
  -- (a notation of the article for the symbol, where nothing is bound or defined with it:
  -- the latest that is read here)
  let stM ← get
  -- (a notation that the result or the proof declares comes before a definition of the
  -- article with the symbol: the result says anew what the symbol is)
  let macroOf (h : Codes) : M (Option SymMacro) := do
    if (lookupLocal sc h).isSome then return none
    match stM.symMacroFor h with
    | some c => if c.env.isSome || (← lookupGlob h).isNone then return some c else return none
    | none => return none
  -- (the notation of one type, `SymMacro.on`: its first term is an element of that type, or
  -- of a subset of it as a domain)
  let fits (c : SymMacro) (a : MT) : M Unit := do
    let some k := c.on | return
    let st0 ← get
    let ty ← tryCatch (do pure (some (← T sc pf a).2)) fun _ => pure none
    set st0
    let ok ← match ty with
      | some (.tvar j) => if j == k then pure true else do
          pure (match ← domainOf j with | some (_, t) => t == .tvar k | none => false)
      | some _ => pure false
      | none => pure true
    unless ok do
      fail E.finding (w!"$" ++ c.sym ++ w!"$ is the notation of " ++ (← tyName (.tvar k)) ++ w!", and here it stands after a term that is no element of it")
  let expand (c : SymMacro) (a b : MT) : MT := MT.substId c.right b 64 (MT.substId c.left a 64 c.body)
  match m with
  | .app (.id h) [a, b] =>
    if h.head? == some 92 && Math.opSyms.contains (h.drop 1) then
      if let some c ← macroOf h then
        fits c a
        return some (← T sc pf (expand c a b))
  | .chain x rs =>
    let named (r : Rel) : M (Option SymMacro) := match r with
      | .named n => macroOf n
      | _ => pure none
    if ← rs.anyM fun (r, _) => do pure (← named r).isSome then
      -- (each step of the chain: the notation's statement, or the relation as it is)
      let rec steps : MT → List (Rel × MT) → M (List MT)
        | _, [] => pure []
        | a, (r, b) :: more => do
          let here : MT ← match ← named r with
            | some c => do fits c a; pure (expand c a b)
            | none => pure (.chain a [(r, b)])
          pure (here :: (← steps b more))
      let ms ← steps x rs
      return some (← T sc pf (match ms with | [one] => one | _ => .conj ms))
    -- (`$(a,b)=1$`: the greatest common divisor)
    let pair (m : MT) : Option (MT × MT) := match m with | .tuple [a, b] | .ival a b true true => some (a, b) | _ => none
    match pair x, rs with
    | some _, [(.eq, .num n)] =>
      fail E.finding (w!"a pair or an open interval is no number; if the greatest common divisor is meant, write $\\gcd(a,b)=" ++ (Nat.toDigits 10 n).map Char.toNat ++ w!"$")
    | _, _ => pure ()
    -- (`$x\ne y\ne z$`)
    if (rs.zip (rs.drop 1)).any fun (a, b) => a.1 == .ne && b.1 == .ne then
      fail E.finding w!"$x\\ne y\\ne z$ does not say whether $x=z$ may hold: write $x\\ne y$ and $y\\ne z$, or that $x$, $y$ and $z$ are pairwise distinct"
    -- (`a_n=O(1)`: of the sequence as a whole)
    let estimate (m : MT) : Bool := match m with | .app (.id [79]) _ | .app (.id [111]) _ => true | _ => false
    if rs.all fun r => aboutTerms r.1 && !estimate r.2 then
      if let some (a, n) ← openTerm sc (x :: rs.map (·.2)) then fail E.finding (openTermText a n)
    -- (`\{a\}=\{b\}`: two sets with one element, or two fractional parts)
    let single (m : MT) : Option MT := match m with | .finset [.tuple _] => none | .finset [e] => some e | _ => none
    let sides := x :: rs.map (·.2)
    if sides.any (fun m => (single m).isSome) && rs.all fun r => r.1 == .eq || r.1 == .ne then
      let st0 ← get
      let isNumber (m : MT) : M Bool := do
        let ty ← tryCatch (do pure (some (← T sc none m).2)) fun _ => pure none
        set st0
        pure (ty == some .real)
      let kinds : List Nat ← sides.mapM fun m => match single m with
        | some a => do pure (if ← isNumber a then 1 else 0)
        | none => do pure (if ← isNumber m then 2 else 0)
      if kinds.contains 1 && !kinds.contains 0 then
        -- (`\{2x\}=2x-\lfloor 2x\rfloor`)
        if kinds.contains 2 then
          fail E.finding w!"braces around one number are the set with this element ($\\{a\\}$), and here they are compared with a number: write parentheses where they only group the term, and a name of its own for the fractional part ($\\operatorname{frac}(a)$)"
        else
          fail E.finding w!"an equation between braces around one number ($\\{a\\}=\\{b\\}$) can be one of sets with one element or one of fractional parts: write $a=b$ for the sets, and a name of its own for the fractional part ($\\operatorname{frac}(a)$)"
    -- (`$(a_n)<(b_n)$`, `$a>0$`, `$2a\le1$` of a sequence `(a_n)`: a sequence is no function on the line. Nor is a list `x_1,\ldots,x_n`)
    if rs.any fun r => [Rel.lt, .le, .gt, .ge].contains r.1 then
      let st ← get
      for s in x :: rs.map (·.2) do
        for k in aloneIn 32 s do
          -- (not where a number has the same letter, `$x_n\to x$`: the letter alone is the number)
          if (st.infSeqs.any fun (e, a) => a == k && (e == st.curEnv || st.curProved == some e)) && (lookupLocalTy (· == .real) sc k).isNone &&
              !(← definedBeside sc k) && (match lookupLocal sc k with | some (_, .fn _ _) => true | _ => false) then
            fail E.finding (w!"$" ++ k ++ w!"$ is a sequence: write the relation of its terms ($" ++ k ++ w!"_n>0$ for all $n$)")
          if (st.seqs.any fun (y, _, _) => y == k) && (match lookupLocal sc k with | some (_, .fn .real .real) => true | _ => false) then
            fail E.finding (w!"$" ++ k ++ w!"$ alone is no number here: it is the letter of the list $" ++ k ++ w!"_1," ++ k ++ w!"_2,\\ldots$. Write the relation of its terms ($" ++
              k ++ w!"_i>0$ for all $i$), or use another letter for the number")
  | _ => pure ()
  match m with
  | .app (.id h) [a] =>
    if h == w!"@twosigns" then
      fail E.finding w!"the signs $\\pm$ do not say here whether one of the two statements holds or both do: write them out ($x=1$ or $x=-1$)"
    if h == w!"@labelside" then
      fail E.finding w!"a numeral alone in parentheses can be a number, the label of a statement or the ideal that the number generates: write the number without parentheses, a statement by its reference ($\\eqref{…}$), an ideal in words"
    if h == w!"@slashmul" then
      -- (`\mathbb{Z}/p\mathbb{Z}`)
      if let .div (.id z) _ := a then if z == w!"\\mathbb{Z}" then fail E.finding finiteField
      fail E.finding w!"a product after a slash does not say what is below it: write $x/(2y)$ or $\\frac{x}{2y}$, or $\\frac{x}{2}y$"
    if h == w!"@openarg" then
      fail E.finding w!"a function name before a product does not say what it applies to: write $\\log(xy)$ or $(\\log x)y$"
    if h == w!"@openquot" then
      fail E.finding w!"a function name before a quotient does not say what it applies to: write $\\log(x/y)$ or $\\frac{\\log x}{y}$"
    if h == w!"@fninv" then
      fail E.finding w!"the exponent $-1$ of a function name is read as the inverse function by some and as the reciprocal by others: write $\\arcsin(x)$ or $\\frac{1}{\\sin(x)}$"
    if h == w!"@opchain" then
      fail E.finding w!"an operation symbol next to another one, or in a sum, does not say which is applied first: write parentheses, $(x\\star y)\\star z$ or $x\\star(y\\star z)$"
    if h == w!"@consecutive" then if let .id ws := a then fail E.stop (consecutiveText ws)
  | .sup (.app (.id h) [a]) e =>
    -- (`\mathbb{E}(X-Y)^2`: the square of the expectation, or the expectation of the square. With one letter in the parentheses it is the first)
    -- (`\mathbb{E}(X\mid Y)^2`: what stands in the parentheses is no term that has a square)
    let one : Bool := isSingle a || (match a with | .hat _ => true | .chain _ ((.dvd, _) :: _) => true | _ => false)
    if !one && [w!"E", w!"\\mathbb{E}", w!"\\operatorname{E}", w!"\\mathrm{E}", w!"Var", w!"var", w!"\\mathbb{V}", w!"\\operatorname{Var}", w!"\\mathrm{Var}"].contains h then
      if (lookupLocal sc h).isNone && (← lookupGlob h).isNone && (← get).vocab.methods.any (·.op == .fn w!"@at") then
        let digits (n : Nat) : Codes := (Nat.toDigits 10 n).map Char.toNat
        let p : Codes := match e with
          | .num n => if n < 10 then digits n else w!"{" ++ digits n ++ w!"}"
          | .neg (.num n) => w!"{-" ++ digits n ++ w!"}"
          | .id [43] => w!"+"
          | .id [45] => w!"-"
          | _ => w!"p"
        if [w!"Var", w!"var", w!"\\mathbb{V}", w!"\\operatorname{Var}", w!"\\mathrm{Var}"].contains h then
          let h := if h.head? == some 92 then h else w!"\\operatorname{" ++ h ++ w!"}"
          fail E.finding (w!"the exponent behind $" ++ h ++ w!"(…)$ can belong to the value or to the term in the parentheses: write $" ++ h ++ w!"((…)^" ++ p ++
            w!")$ or $(" ++ h ++ w!"(…))^" ++ p ++ w!"$")
        fail E.finding (w!"the exponent behind $" ++ h ++ w!"(…)$ can belong to the value or to the term in the parentheses: write $" ++ h ++ w!"[(…)^" ++ p ++
          w!"]$ or $(" ++ h ++ w!"[…])^" ++ p ++ w!"$")
  | .app (.id h) [_, _] =>
    if h.head? == some 92 && Math.opSyms.contains (h.drop 1) then
      if (lookupLocal sc h).isNone && (← lookupGlob h).isNone then
        fail E.finding (w!"$" ++ h ++ w!"$ is the operation that a sentence binds with it (Let $" ++ h ++ w!"$ be a binary operation on $X$.) or that the article defines (For $x,y\\in X$ let $x" ++ h ++ w!" y=…$.), and here it is neither")
  | _ => pure ()
  let shaped : Bool := match m with
    | .app (.id op) [_, _] => op == w!"\\times"
    | .tuple [_, _] => true
    | .sub _ (.num i) => i == 1 || i == 2
    | _ => false
  if !shaped then return none
  let some (cF, cS, cM, _) ← pairConsts | return none
  let st0 ← get
  let r ← tryCatch (do
      match m with
      | .app (.id _) [a, b] =>
        let (at_, aty) ← T sc pf a
        let (bt, bty) ← T sc pf b
        let (.fn ta .prop, .fn tb .prop) := (aty, bty) | pure none
        let some k ← productIn sc ta tb | pure none
        let P := Ty.tvar k
        let whole (t : Tm) : Bool := match t with | .lam _ .tt .tt => true | _ => false
        let inA : Tm := .app (shift 1 0 at_) (.app (.constAt cF [P, ta, tb]) (.loc 0))
        let inB : Tm := .app (shift 1 0 bt) (.app (.constAt cS [P, ta, tb]) (.loc 0))
        let body : Tm := if whole at_ && whole bt then .tt else if whole at_ then inB else if whole bt then inA else .and inA inB
        pure (some (Tm.lam P .tt body, Ty.fn P .prop))
      | .tuple [a, b] =>
        let (at_, aty) ← T sc pf a
        let (bt, bty) ← T sc pf b
        let some k ← productIn sc aty bty | pure none
        pure (some (Tm.app (.app (.constAt cM [.tvar k, aty, bty]) at_) bt, Ty.tvar k))
      | .sub (.id v) (.num i) =>
        -- (a letter with the subscript as its name is that variable)
        if (lookupLocal sc (v ++ [95] ++ (Nat.toDigits 10 i).map Char.toNat)).isSome then pure none else
        if (lookupLocal sc v).isNone then pure none else
        -- (the variable as the object that it is: an element of a domain of pairs is a pair)
        let (t, ty) ← T sc pf (.id v)
        let .tvar k := ty | pure none
        let some (ta, tb) ← pairsOf k | pure none
        if i == 1 then pure (some (Tm.app (.constAt cF [.tvar k, ta, tb]) t, ta))
        else pure (some (Tm.app (.constAt cS [.tvar k, ta, tb]) t, tb))
      -- (a component of a value that is a pair, `$g(x)_2$`)
      | .sub (.app h as) (.num i) =>
        let (t, ty) ← T sc pf (.app h as)
        let .tvar k := ty | pure none
        let some (ta, tb) ← pairsOf k | pure none
        if i == 1 then pure (some (Tm.app (.constAt cF [.tvar k, ta, tb]) t, ta))
        else pure (some (Tm.app (.constAt cS [.tvar k, ta, tb]) t, tb))
      | _ => pure none) fun _ => pure none
  if r.isNone then set st0
  pure r

/-- The constructors of two types in a type (`C ⥤ D` in the natural transformations `F ⟶ G`). -/
def twoArgCons : Ty → List Nat
  | .tapp (.tapp (.tcon k) a) b => [k] ++ twoArgCons a ++ twoArgCons b
  | .tapp f a => twoArgCons f ++ twoArgCons a
  | _ => []

/-- Whether the type `k` of the article is a category of functors (`Doc.newFunctorCat`). -/
def isFunctorCat (k : Nat) : M Bool := do
  let some fc ← functorCatClass | return false
  pure ((← classesOf k).any fun cl => (cl.conApp.map (·.1)) == some fc)

/-- Whether the article has bound a category of functors (`Doc.newFunctorCat`). -/
def anyFunctorCat : M Bool := do
  let some fc ← functorCatClass | return false
  pure ((← get).tyVars.any fun (e : Codes × List Ty) => e.2.any fun cl => (cl.conApp.map (·.1)) == some fc)

/-- Whether the objects of the sort `t` have components: a sort that names a constructor with a
composition (`builtComposition`: functors and natural transformations between categories of the
article), and a category of functors that the reading binds and its morphisms
(`Doc.newFunctorCat`: `X_c` of an object, `\alpha_c` of a morphism). -/
def hasComponents (t : Ty) : M Bool := do
  if !(← (twoArgCons t).filterM fun k => do pure (← builtComposition k).isSome).isEmpty then return true
  match t with
  | .tapp (.tcon _) (.tvar k) => isFunctorCat k
  | .tvar k => isFunctorCat k
  | _ => pure false

/-- The value at an argument of a composite that a formula gives, of a sort with components (one that
names a constructor with a composition, `builtComposition`): `(\beta\circ\alpha)(X)` of two natural
transformations, the method `.call` of the sort whose argument has the argument's type (Mathlib
`(α ≫ β).app X`). `none` of any other sort. -/
def componentAt (c : Tm) (cty : Ty) (a : Tm) (aty : Ty) : M (Option (Tm × Ty)) := do
  unless ← hasComponents cty do return none
  let calls ← methodsOf cty .call
  match calls.find? (fun (_, mty) => match mty with | .fn _ (.fn a' _) => a' == aty | _ => false) with
  | some (cm, mty) => pure (some (Tm.app (.app cm c) a, resultTy 2 mty))
  | none => pure none

/-- Whether a superscript is `\mathrm{op}` (`\operatorname{op}`, `\text{op}`): the opposite. -/
def isOpSup (e : MT) : Bool :=
  match e with
  | .id n => n == w!"op"
  | .text n => n == w!"op"
  | _ => false

/-- `b^{\mathrm{op}}`, read by `T`, where the scope has bound the opposite of a category
(`Doc.newOpposite`): of the category `C`, all of its opposite (a domain, `$X\in C^{\mathrm{op}}$`);
of an object `X` of `C`, the object `op X` of the opposite, and of an object of the opposite,
the object `unop X` of `C`; the same of a morphism (`f.op`, `f.unop`); of a functor `F\colon C\to
D` where both opposites are bound, the functor `F.op` between them. The constants are the
vocabulary's by their roles (`oppositeConsts`). `none` for any other formula. -/
def oppositeTerm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (b : MT) : M (Option (Tm × Ty)) := do
  if (lookupLocal sc w!"op").isSome || (← lookupGlob w!"op").isSome then return none
  let some (cOp, cUnop, _, cHOp, cHUnop, cFOp) ← oppositeConsts | return none
  let V := (← get).vocab
  -- (the constructors of the sorts of morphisms and of functors, from the types of the constants)
  let arrK : Option Nat := match (V.const? cHOp).getD .prop with
    | .fn (.tapp (.tcon k) _) _ => some k
    | _ => none
  let funK : Option Nat := match (V.const? cFOp).getD .prop with
    | .fn (.tapp (.tapp (.tcon k) _) _) _ => some k
    | _ => none
  -- (the category itself: all of its opposite)
  if let .id n := b then
    if let some (_, .kind k) := lookupLocal sc n then
      if let some o ← oppositeIn sc (.tvar k) then
        return some (.lam (.tvar o) .tt .tt, .fn (.tvar o) .prop)
      return none
  let st0 ← get
  let some (z, t) ← tryCatch (some <$> T sc pf b) (fun _ => pure none) | do set st0; return none
  -- (of an object or a morphism of an opposite, the one of the category it is the opposite of:
  -- `(X^{\mathrm{op}})^{\mathrm{op}}` is `X`)
  match t with
  | .tvar k =>
    if let some c ← oppositeOf k then return some (.app (.constAt cUnop [t, c]) z, c)
    if let some o ← oppositeIn sc t then return some (.app (.constAt cOp [.tvar o, t]) z, .tvar o)
  | .tapp (.tcon k) (.tvar j) =>
    if arrK == some k then
      if let some c ← oppositeOf j then
        return some (.app (.constAt cHUnop [.tvar j, c]) z, .tapp (.tcon k) c)
      if let some o ← oppositeIn sc (.tvar j) then
        return some (.app (.constAt cHOp [.tvar o, .tvar j]) z, .tapp (.tcon k) (.tvar o))
  | .tapp (.tapp (.tcon k) a) c =>
    if funK == some k then
      if let (.tvar a', .tvar c') := (a, c) then
        if (← oppositeOf a').isNone && (← oppositeOf c').isNone then
          if let (some ao, some co) := (← oppositeIn sc a, ← oppositeIn sc c) then
            let r : Ty := .tapp (.tapp (.tcon k) (.tvar ao)) (.tvar co)
            ensureBuiltSort r
            return some (.app (.constAt cFOp [.tvar ao, .tvar co, a, c]) z, r)
  -- (all of an opposite, `(C^{\mathrm{op}})^{\mathrm{op}}`: all of its opposite, where it is bound)
  | .fn (.tvar k) .prop =>
    if z == .lam (.tvar k) .tt .tt then
      if let some o ← oppositeIn sc (.tvar k) then
        return some (.lam (.tvar o) .tt .tt, .fn (.tvar o) .prop)
  | _ => pure ()
  set st0
  return none

/-- `$M\otimes_R N$` and `$m\otimes n$`, read by `T`, where the scope has bound the tensor
product (`Doc.newTensor`): of two modules, all of the tensor product (a domain, `$t\in
M\otimes_R N$`); of two elements, their pure tensor (the constant of the role `tmul`, Mathlib
`m ⊗ₜ[R] n`); of two linear maps, their tensor product (the constant of the role `tensor map`, Mathlib
`TensorProduct.map f g`). Without the subscript, the tensor product of the two over the one ring over
which the scope has bound one. `none` for any other formula. -/
def tensorTerm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option (Tm × Ty)) := do
  let .app (.id h) args := m | return none
  if h != w!"\\otimes" then return none
  let some (_, cM) ← tensorConsts | return none
  let (a, b, r?) ← match args with
    | [a, b] => pure (a, b, none)
    | [a, b, r] => pure (a, b, some r)
    | _ => return none
  let st0 ← get
  let r ← tryCatch (do
      -- (the ring of the subscript: a type of the article, all of it)
      let rt? : Option (Option Ty) ← match r? with
        | some r => do
          let (rtm, rty) ← T sc pf r
          match rtm, rty with
          | .lam (.tvar k) .tt .tt, .fn (.tvar k') .prop => pure (if k == k' then some (some (Ty.tvar k)) else none)
          | _, _ => pure none
        | none => pure (some none)
      let some rt := rt? | return none
      let (at_, aty) ← T sc pf a
      let (bt, bty) ← T sc pf b
      match at_, aty, bt, bty with
      -- (two modules: all of their tensor product)
      | .lam (.tvar ka) .tt .tt, .fn (.tvar ka') .prop, .lam (.tvar kb) .tt .tt, .fn (.tvar kb') .prop =>
        if ka != ka' || kb != kb' then return none
        let some (k, _) ← tensorIn sc rt (.tvar ka) (.tvar kb) | return none
        pure (some (Tm.lam (.tvar k) .tt .tt, Ty.fn (.tvar k) .prop))
      -- (two elements: their pure tensor)
      | _, .tvar ka, _, .tvar kb =>
        let some (k, tr) ← tensorIn sc rt (.tvar ka) (.tvar kb) | return none
        pure (some (Tm.app (.app (.constAt cM [.tvar k, tr, .tvar ka, .tvar kb]) at_) bt, Ty.tvar k))
      -- (two maps `f\colon M\to M'`, `g\colon N\to N'`: their tensor product, the map from `M ⊗ N` to
      -- `M' ⊗ N'` of the constant of the role `tensor map`, where both tensor products are bound)
      | _, .fn (.tvar ka) (.tvar ka'), _, .fn (.tvar kb) (.tvar kb') =>
        let some cMap := (← get).vocab.role? w!"tensor map" | return none
        let some (kx, tr) ← tensorIn sc rt (.tvar ka) (.tvar kb) | return none
        let some (ky, _) ← tensorIn sc (some tr) (.tvar ka') (.tvar kb') | return none
        -- (with the domains of the notion of the constant: the maps are linear, which the claim
        -- asks where it is made; without such a notion nothing is read)
        let v : Tm := .constAt cMap [.tvar kx, .tvar ky, tr, .tvar ka, .tvar kb, .tvar ka', .tvar kb']
        let some n := (← get).vocab.notions.find? (·.value == v) | return none
        pure (some (← applyAll n.value n.ty n.doms [(at_, aty), (bt, bty)]))
      | _, _, _, _ => pure none) fun _ => pure none
  if r.isNone then set st0
  pure r

/-- `$X\otimes Y$`, `$f\otimes g$`, `$X\otimes g$`, `$f\otimes Y$` of objects and morphisms of a
category with a tensor product (a monoidal category), read by `T`: the method `\otimes` of the
vocabulary at the type of the first factor whose constant takes the type of the second (the tensor
product of two objects, of two morphisms, the whiskerings). `none` for any other formula, where the
article defines `\otimes`, or where no such method takes the two factors: the reading then goes on as
before (`tensorTerm` reads the tensor products of modules first). -/
def monoidalTensorTerm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option (Tm × Ty)) := do
  let .app (.id h) [x, y] := m | return none
  if h != w!"\\otimes" then return none
  if (lookupLocal sc h).isSome || (← lookupGlob h).isSome then return none
  let st0 ← get
  let r ← tryCatch (do
      let (a, ta) ← T sc pf x
      let (b, tb) ← T sc pf y
      let ms ← methodsOf ta (.fn h)
      match ms.find? (fun (_, cty) => match cty with
          | .fn u (.fn v _) => u == ta && v == tb
          | _ => false) with
      | some (c, cty) => pure (some (Tm.app (.app c a) b, resultTy 2 cty))
      | none => pure none) fun _ => pure none
  if r.isNone then set st0
  pure r

/-- The constants of a product category by their roles in the vocabulary (`Vocab.constIncl`):
the two components of a morphism (`hom first`, `hom second`), the pair of two morphisms
(`hom pair`), the product of two functors (`functor prod`) and the pair of two functors with one
domain (`functor pair`). -/
def prodCatConsts : M (Option (Nat × Nat × Nat × Nat × Nat)) := do
  let V := (← get).vocab
  let at_ (r : Codes) : Option Nat := V.role? r
  pure (do some (← at_ w!"hom first", ← at_ w!"hom second", ← at_ w!"hom pair", ← at_ w!"functor prod", ← at_ w!"functor pair"))

/-- The notation of a product category `P` of `C` and `D` (`Doc.newProduct`, `prodCatOf`) for its
morphisms and its functors, read by `T`: `$(f,g)$` of a morphism of `C` and one of `D` is the
morphism of `P` (Mathlib `(f, g)`); `$h_1$`, `$h_2$` of a morphism of `P` are its components
(`h.1`, `h.2`); `$F\times G$` of functors `F\colon A\to C`, `G\colon B\to D` is the functor from
the product category of `A` and `B` to that of `C` and `D` (`F.prod G`); `$(F,G)$` of functors
`F\colon A\to C`, `G\colon A\to D` is the functor from `A` to `P` (`F.prod' G`). Each where the
scope has bound the product categories. `none` for any other formula. (The objects are the
pairs of a product, `productTerm`.) -/
def prodCatTerm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option (Tm × Ty)) := do
  let shaped : Bool := match m with
    | .app (.id op) [_, _] => op == w!"\\times"
    | .tuple [_, _] => true
    | .sub (.id _) (.num i) => i == 1 || i == 2
    | _ => false
  if !shaped then return none
  -- (only where the article has bound a product category)
  let some pc ← prodCatClass | return none
  unless (← get).tyVars.any (fun (e : Codes × List Ty) => e.2.any fun cl => (cl.conApp.map (·.1)) == some pc) do return none
  let some (cHF, cHS, cHP, cFP, cFQ) ← prodCatConsts | return none
  let V := (← get).vocab
  -- (the product of two natural transformations, `\alpha\times\beta`: a role of its own, which a
  -- vocabulary may not have)
  let cNP : Option Nat := V.role? w!"nat prod"
  -- (the constructors of the sorts of morphisms and of functors, from the types of the constants)
  let arrK : Option Nat := match (V.const? cHF).getD .prop with
    | .fn (.tapp (.tcon k) _) _ => some k
    | _ => none
  let funK : Option Nat := match (V.const? cFP).getD .prop with
    | .fn (.tapp (.tapp (.tcon k) _) _) _ => some k
    | _ => none
  let (some arrK, some funK) := (arrK, funK) | return none
  let st0 ← get
  let r ← tryCatch (do
      match m with
      | .sub (.id v) (.num i) =>
        -- (a letter with the subscript as its name is that variable)
        if (lookupLocal sc (v ++ [95] ++ (Nat.toDigits 10 i).map Char.toNat)).isSome then pure none else
        if (lookupLocal sc v).isNone then pure none else
        let (t, ty) ← T sc pf (.id v)
        let .tapp (.tcon k) (.tvar p) := ty | pure none
        if k != arrK then pure none else
        let some (a, b) ← prodCatOf p | pure none
        if i == 1 then pure (some (Tm.app (.constAt cHF [.tvar p, a, b]) t, Ty.tapp (.tcon k) a))
        else pure (some (Tm.app (.constAt cHS [.tvar p, a, b]) t, Ty.tapp (.tcon k) b))
      | .tuple [x, y] =>
        let (xt, xty) ← T sc pf x
        let (yt, yty) ← T sc pf y
        match xty, yty with
        | .tapp (.tcon k) a, .tapp (.tcon k') b =>
          if k != arrK || k' != arrK then pure none else
          let some p ← prodCatIn sc a b | pure none
          pure (some (Tm.app (.app (.constAt cHP [.tvar p, a, b]) xt) yt, Ty.tapp (.tcon k) (.tvar p)))
        | .tapp (.tapp (.tcon k) a) c, .tapp (.tapp (.tcon k') a') d =>
          if k != funK || k' != funK || a != a' then pure none else
          let some p ← prodCatIn sc c d | pure none
          let r : Ty := .tapp (.tapp (.tcon k) a) (.tvar p)
          ensureBuiltSort r
          pure (some (Tm.app (.app (.constAt cFQ [.tvar p, c, d, a]) xt) yt, r))
        | _, _ => pure none
      | .app (.id _) [x, y] =>
        let (xt, xty) ← T sc pf x
        let (yt, yty) ← T sc pf y
        -- (of two natural transformations, morphisms of the sorts of functors from `a` to `c` and
        -- from `b` to `d`: their product, between the products of their functors, `nat prod`)
        if let (.tapp (.tcon n) (.tapp (.tapp (.tcon k) a) c), .tapp (.tcon n') (.tapp (.tapp (.tcon k') b) d), some cN) :=
            (xty, yty, cNP) then
          if n != arrK || n' != arrK || k != funK || k' != funK then pure none else
          let some p ← prodCatIn sc a b | pure none
          let some q ← prodCatIn sc c d | pure none
          let r : Ty := .tapp (.tapp (.tcon k) (.tvar p)) (.tvar q)
          ensureBuiltSort r
          pure (some (Tm.app (.app (.constAt cN [.tvar p, .tvar q, a, b, c, d]) xt) yt, Ty.tapp (.tcon n) r))
        else
        let (.tapp (.tapp (.tcon k) a) c, .tapp (.tapp (.tcon k') b) d) := (xty, yty) | pure none
        if k != funK || k' != funK then pure none else
        let some p ← prodCatIn sc a b | pure none
        let some q ← prodCatIn sc c d | pure none
        let r : Ty := .tapp (.tapp (.tcon k) (.tvar p)) (.tvar q)
        ensureBuiltSort r
        pure (some (Tm.app (.app (.constAt cFP [.tvar p, .tvar q, a, b, c, d]) xt) yt, r))
      | _ => pure none) fun _ => pure none
  if r.isNone then set st0
  pure r

/-- A formula that names a type of the article as a whole: a letter that the scope binds as a
type (`D`), or a formula that `T` reads as all of a type (`C^{\mathrm{op}}`,
`\mathrm{Fun}(C,D)`). -/
def wholeTypeOf (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option Ty) := do
  if let .id n := m then
    if let some (_, .kind k) := lookupLocal sc n then return some (.tvar k)
  let st0 ← get
  match ← tryCatch (some <$> T sc pf m) (fun _ => pure none) with
  | some (.lam (.tvar k) .tt .tt, .fn (.tvar k') .prop) =>
    if k == k' then return some (.tvar k)
    set st0
    return none
  | _ =>
    set st0
    return none

/-- The role `built:N` of a type that the vocabulary builds from several types of the article, or from
objects of sorts of them (`$\mathrm{Comma}(F,G)$` of two functors): its constant, the constructor of the
class that the role asks of the type and the types `par 1`, …, `par n` that it is built from, their
number, and the sorts of the objects that the constant takes. The types come first in the class, in
their order, then the type built (`[par 1, …, par n, par 0]`). -/
def builtRoleN (nm : Codes) : M (Option (Nat × Nat × Nat × List Ty)) := do
  let V := (← get).vocab
  let some cH := V.role? (w!"built:" ++ nm) | return none
  let some (oc, n) := (V.needs cH).findSome? (fun c => match c.conApp with
    | some (k, as) =>
      let n := as.length - 1
      if 1 ≤ n && as == ((List.range n).map fun i => Ty.par (i + 1)) ++ [.par 0] then some (k, n) else none
    | none => none) | return none
  let rec doms : Ty → List Ty
    | .fn a b => a :: doms b
    | _ => []
  pure (some (cH, oc, n, doms ((V.const? cH).getD .prop)))

/-- What `$\mathrm{N}(a_1,\ldots,a_m)$` is built from (`builtArgs`): the constant and the constructor of
the role, the types in the order of the role, and the objects with their letters. -/
structure BuiltArgs where
  const : Nat
  con : Nat
  tys : List Ty
  objs : List (Codes × Tm)

/-- The arguments of `$\mathrm{N}(a_1,\ldots,a_m)$` for a role `built:N`, read by `T`: each is a type of the
article as a whole (a letter, or a type that the reading has built, `\mathrm{Kar}(C)`, `C^{\mathrm{op}}`), or
the letter of an object of the scope. The objects are those that the constant of the role takes, in
their order, and their sorts say of which types they are; the types are the others, in their order.
`none` where this does not determine each of the types, or where the article gives `N` a meaning of
its own. -/
def builtArgs (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option BuiltArgs) := do
  let .app (.id nm) args := m | return none
  if (lookupLocal sc nm).isSome then return none
  let some (cH, oc, n, doms) ← builtRoleN nm | return none
  if (← lookupGlob nm).isSome then return none
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  let mut tys : List Ty := []
  let mut objs : List (Codes × Tm × Ty) := []
  for a in args do
    let obj : Option (Codes × Tm × Ty) := match a with
      | .id x => match lookupLocal sc x <|> lookupLocal env x with
        | some (_, .kind _) | none => none
        | some (j, t) => some (x, .loc j, t)
      | _ => none
    if let some o := obj then objs := objs ++ [o] else
    if let .id x := a then
      if let some (_, .kind k) := lookupLocal sc x <|> lookupLocal env x then
        tys := tys ++ [.tvar k]
        continue
    let some t ← wholeTypeOf T sc pf a | return none
    tys := tys ++ [t]
  unless objs.length == doms.length do return none
  let some σ := (doms.zip (objs.map (·.2.2))).foldl (fun (acc : Option (List (Nat × Ty))) (d, t) =>
      acc.bind (Ty.parsAt d t)) (some []) | return none
  let open_ := ((List.range n).map (· + 1)).filter fun i => (σ.lookup i).isNone
  unless open_.length == tys.length do return none
  let σ := σ ++ open_.zip tys
  pure (some ⟨cH, oc, (List.range n).map fun i => (σ.lookup (i + 1)).getD (.par (i + 1)), objs.map fun o => (o.1, o.2.1)⟩)

/-- The type of the scope that the binder of `$\mathrm{N}(a_1,\ldots,a_m)$` has bound (`Doc.newBuiltN`), for
its arguments `b`: the type with the class of the role at the types of `b`. Where it is built from
objects, the innermost binder with their letters in its name, bound after the binders of these
letters, so that a later binder of a letter is another object. -/
def builtInN (sc : Scope) (nm : Codes) (b : BuiltArgs) : M (Option Nat) := do
  let is (k : Nat) : M Bool := do
    pure ((← classesOf k).any fun cl => cl.conApp == some (b.con, b.tys ++ [.tvar k]))
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  if b.objs.isEmpty then
    for (_, t) in sc ++ env do
      if let .kind k := t then
        if ← is k then return some k
    return none
  let name := builtName nm ((b.objs.map (·.1)).intersperse [44]).flatten
  let find (s : Scope) : Option Nat := match lookupLocal s name with
    | some (i, .kind k) =>
      if b.objs.any fun o => (lookupLocal s o.1).any (·.1 < i) then none else some k
    | _ => none
  let some k := find sc <|> find env | return none
  if ← is k then return some k
  return none

/-- The entries of the vocabulary whose constants need the class `oc` of a type that the reading builds
from several types (`builtArgs`), read at that type `o` and the types `tys` that it is built from, in
the order of the class: `[o, t_1, …, t_n]` (`ensureClassEntries`, for any number of types). Once for
each type `o`. -/
def ensureBuiltEntries (oc : Nat) (o : Ty) (tys : List Ty) : M Unit := do
  let st ← get
  let mark : Ty := .fn o (.tcon oc)
  if st.genericAt.contains mark then return
  let V := st.vocab
  let isOc (c : Ty) : Bool := (c.conApp.map (·.1)) == some oc
  let need (t : Tm) : Bool := (V.needsOf t).any isOc
  let P : Generic := V.generic.keep (fun a => need a.pred) (fun n => need n.pred || (n.arg.any fun a => need a.2.2))
    (fun m => need m.pred) (fun n => need n.value) (fun m => (V.needs m.const).any isOc) (Vocab.mayNeed oc)
  let classes := st.tyVars.map fun (x : Codes × List Ty) => x.2
  let D := V.addedFor P (o :: tys) ((o :: tys).flatMap (V.classesAt classes))
  set { st with genericAt := st.genericAt ++ [mark], vocab := V.withAdded [D] }
  -- (the entries about maps, of which the functors are part, between `o` and a type that one of these
  -- entries goes to or from, `the first projection of $v$`: at no other pair, since each costs)
  let ends : List (Ty × Ty) := (D.notions.filterMap fun (n : Notion) => match (resultTy 8 n.ty).conApp with
    | some (_, [a, b]) => if (a == o && tys.contains b) || (b == o && tys.contains a) then some (a, b) else none
    | _ => none).eraseDups
  for (a, b) in ends do ensureMaps (.fn a b)

/-- `$\mathrm{N}(a_1,\ldots,a_m)$` of several arguments, or of one that is no letter, read by `T`, where the
scope has bound the type that it builds (`Doc.newBuiltN`): all of that type, as `builtTerm`. -/
def builtTermN (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option (Tm × Ty)) := do
  let .app (.id nm) args := m | return none
  let some b ← builtArgs T sc pf m
    | if args.length < 2 || (lookupLocal sc nm).isSome || (← builtRoleN nm).isNone || (← lookupGlob nm).isSome then return none
      fail E.finding (w!"$\\mathrm{" ++ nm ++ w!"}(…)$ does not fit its arguments: the vocabulary builds it from two categories (Join), from two functors to the same category (Comma), from an object and a functor to its category (StructuredArrow, the object first; CostructuredArrow, the functor first)")
  let some k ← builtInN sc nm b | return none
  return some (.lam (.tvar k) .tt .tt, .fn (.tvar k) .prop)

/-- `\mathrm{Fun}(D,E)` (`\operatorname{Fun}(D,E)`), read by `T`, where the scope has bound the
category of the functors from `D` to `E` (`Doc.newFunctorCat`): all of it (a domain, `$X\in
\mathrm{Fun}(D,E)$`, the target of a functor `$F\colon C\to\mathrm{Fun}(D,E)$`). `none` for
any other formula, and where the article gives `\mathrm{Fun}` a meaning of its own. -/
def functorCatTerm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (m : MT) : M (Option (Tm × Ty)) := do
  let .app (.id n) [a, b] := m | return none
  unless n == w!"Fun" do return none
  if (lookupLocal sc n).isSome || (← lookupGlob n).isSome then return none
  if (← functorCatClass).isNone then return none
  let some d ← wholeTypeOf T sc pf a | return none
  let some e ← wholeTypeOf T sc pf b | return none
  if let some o ← functorCatIn sc d e then
    return some (.lam (.tvar o) .tt .tt, .fn (.tvar o) .prop)
  return none

/-- The words of a notion's name with `$` for each of its variables, as `Natural.valueInWords` writes them. -/
def notionWords (p : Phrase) : Option Codes :=
  ((p : List PItem).mapM fun (i : PItem) => match i with | .w w => some w | .v => some w!"$" | _ => (none : Option Codes)).map
    fun (ws : List Codes) => (ws.intersperse [32]).flatten

/-- The finding about words that the vocabulary has for several kinds of arguments, `the distance between $P$ and $Q$` of points, of vertices and of numbers, where a definition does not say what its
arguments are (`St.argsOpen`): that a letter without a word is taken for a number decides nothing. `cands`: the notions with these words. -/
def kindNotSaid (st : St) (words : Codes) (cands : List Notion) (args : List MT) : Option Codes :=
  let several : Bool := cands.any fun n => cands.any fun n' => !(n'.ty == n.ty && n'.value == n.value)
  let isOpen : Bool := args.any fun a => match a with | .id v => st.argsOpen.contains v && !Math.isIndexLetter v | _ => false
  if several && isOpen then
    some ([34] ++ words ++ w!"\" has a meaning for each kind of argument: say the kind of the argument with a noun before its letter (… of a permutation $\\sigma$)") else none

/-- A value in the words of a notion of the vocabulary, with its arguments: `the length of $P$` in a definition is the
formula `@the length of $(P)` (`Natural.valueInWords`). The notion with these words whose arguments have the types that
it asks; two such notions are ambiguous. -/
def wordValue (mem : Scope → Tm × Ty → MT → M Tm) (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (m : MT) : M (Option (Tm × Ty)) := do
  let .app (.id s) args := m | return none
  if s.take 5 != w!"@the " then return none
  let args := match args with
    | [.tuple xs] => xs
    | [.interval a b] => [a, b]
    | xs => xs
  let ts ← args.mapM (T sc none)
  for (_, t) in ts do
    ensureSetOf t
    ensureMaps t
  let st ← get
  let cands := st.vocab.notions.filter fun n => notionWords n.name == some (s.drop 5)
  let mut fits : List Notion := []
  for n in cands do
    let ok ← tryCatch (do let _ ← applyAll n.value n.ty n.doms ts; pure true) fun _ => pure false
    set st
    if ok && !fits.any fun n' => n'.ty == n.ty && n'.value == n.value then fits := fits ++ [n]
  match fits, cands with
  | [n], _ =>
    if let some why := kindNotSaid st (s.drop 5) cands args then fail E.stop why
    match ← valueOnDomain mem (T sc none) sc n (args.zip ts) with
    | some v => pure (some v)
    | none => some <$> applyAll n.value n.ty n.doms ts
  | [], [] => fail E.noun (s.drop 5)
  | [], n :: _ => some <$> applyAll n.value n.ty n.doms ts
  | _, _ => fail E.ambiguous ([34] ++ s.drop 5 ++ w!"\" has several meanings for these arguments")

/-- The meanings of a notation that has several (`Notation.rewriteOver`): the article's, and the ordinary one of its
operator. -/
def altsOf : MT → Option (List MT × Option MT)
  | .app (.id h) args =>
    if h != w!"\\@alt" then none else
    let xs := match args with
      | [.tuple xs] => xs
      | [.interval a b] => [a, b]
      | xs => xs
    let stdOf (x : MT) : Option MT := match x with
      | .app (.id s) [m] => if s == w!"\\@std" then some m else none
      | _ => none
    some (xs.filter fun x => (stdOf x).isNone, xs.findSome? stdOf)
  | _ => none

/-- The meaning of such a notation for its arguments: the one that the article writes for their kinds, and only where
there is none the ordinary meaning of the operator (`$V\setminus W$` of two sets, where the article writes
`$G\setminus F$` for a graph and a set of edges). Two that fit are a finding. A letter that nothing explains is one
in every meaning. -/
def pickAlt (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (own : List MT) (std : Option MT) : M MT := do
  let st ← get
  let try_ (m : MT) : M (Option Err) := do
    let r ← tryCatch (do let _ ← T sc none m; pure none) fun e => pure (some e)
    set st
    pure r
  let mut fits : List MT := []
  let mut first : Option Err := none
  for m in own do
    match ← try_ m with
    | none => fits := fits ++ [m]
    | some e =>
      if e.code == E.free || e.code == E.undefined || e.code == E.final then throw e
      if first.isNone then first := some e
  match fits, std with
  | [m], _ => pure m
  | [], some m =>
    match ← try_ m with
    | none => pure m
    | some _ => throw (first.getD ⟨E.type, []⟩)
  | [], none => throw (first.getD ⟨E.type, []⟩)
  | _, _ => fail E.finding w!"two conventions give this notation different meanings for these arguments. Use different symbols or remove one convention"

/-- `$\|x\|$` where the article defines this sign itself (`For $x\in\mathbb{R}$, let $\|x\|=x+1$.`): its definition at `x`, if `x` is an object of the
kind that the definition is about. -/
def ownNorm (T : Scope → PF → MT → M (Tm × Ty)) (sc : Scope) (pf : PF) (x : MT) : M (Option (Tm × Ty)) := do
  if !(← get).globs.any (·.key == w!"@norm") then return none
  let some (i, g) ← lookupGlob w!"@norm" | return none
  let st0 ← get
  let r ← tryCatch (some <$> T sc pf x) fun _ => do set st0; pure none
  let some (t, ty) := r | return none
  let (hd, hty, doms) ← withImplicit sc i g
  match hty with
  | .fn a _ =>
    if a != ty then
      set st0
      return none
    let (v, vty, _) ← applyAllD hd hty doms [(t, ty)]
    pure (some (v, vty))
  | _ => do
    set st0
    pure none

/-- The side of a relation with a modulus behind it, `b\pmod m`: the two. -/
def withModulus : MT → Option (MT × MT)
  | .app (.id md) [y, m] => if md == w!"@mod" then some (y, m) else none
  | _ => none

/-- The links of a chain of several relations with a modulus, `a\equiv b\equiv c\pmod m`, `a=b\equiv c\pmod m`, one by one. A modulus is that of the congruences before it
too, up to one that has its own. -/
def modularLinks (x : MT) (rest : List (Rel × MT)) : Option (List MT) :=
  if rest.length < 2 || !rest.any (fun l => (withModulus l.2).isSome) then none else
  let links : List (Rel × MT) := (rest.foldr (fun (l : Rel × MT) (acc : List (Rel × MT) × Option MT) => match withModulus l.2, l.1, acc.2 with
    | some (_, m), _, _ => (l :: acc.1, some m)
    | none, .equiv, some m => ((l.1, .app (.id w!"@mod") [l.2, m]) :: acc.1, some m)
    | _, _, m => (l :: acc.1, m)) ([], none)).1
  let sides : List MT := x :: rest.map fun l => ((withModulus l.2).map (·.1)).getD l.2
  some ((sides.zip links).map fun (a, l) => .chain a [l])

/-- The set of pairs `\{(e_1(v),e_2(v)) : v\in D\}`, as `\{(e_1(v),e_2(v)) : φ\}` with the condition `v\in D`: the relation `(p,q) ↦ ∃ v ∈ D, p = e_1 ∧ q = e_2`. In the braces
of such a set `(a,b)` is a pair, whatever `D` is, and no interval. The range binds `v`, also where a letter in force has this name. -/
def pairsOver (term : Scope → MT → M (Tm × Ty)) (member : Scope → Tm × Ty → MT → M Tm) (sc : Scope) (e1 e2 : MT) (v : Codes) (dom : MT) : M (Tm × Ty) := do
  let st0 ← get
  -- (a set of elements of a type)
  let typed : Option (Tm × Ty) ← tryCatch (do
      let (s, sty) ← term sc dom
      match sty with
      | .fn et .prop => pure (if et == .real then none else some (s, et))
      | _ => pure none) fun _ => pure none
  set st0
  let vty : Ty := match typed with | some (_, et) => et | none => .real
  let sc' : Scope := (v, vty) :: (w!"", .real) :: (w!"", .real) :: sc
  let m : Tm ← match typed with
    | some (s, _) => pure (Tm.app (shift 3 0 s) (.loc 0))
    | none => do
      let m ← member sc' (.loc 0, .real) dom
      pure (match declaredInt (← get) v (.loc 0) with | .tt => m | i => .and i m)
  let a ← asReal (← term sc' e1)
  let b ← asReal (← term sc' e2)
  pure (.lam .real .tt (.lam .real .tt (.ex vty (.and m (.and (.eq (.loc 2) a) (.eq (.loc 1) b))))), .fn .real (.fn .real .prop))

-- (the compiler needs more than its default budget for a definition of this size)
set_option maxHeartbeats 800000 in
/-- Elaborate a formula. Fuel bounds the recursion (kernel-reducible). -/
def term : Nat → Scope → PF → MT → M (Tm × Ty)
  | 0, _, _, _ => fail E.unsupported
  | f + 1, sc, pf, m0 => do
    -- (a notation of the article with several meanings)
    if let some (own, std) := altsOf m0 then return ← term f sc pf (← pickAlt (term f) sc own std)
    -- (a norm that the article defines)
    if let .app (.id n) [x] := m0 then
      if n == w!"@norm" then if let some r ← ownNorm (term f) sc pf x then return r
    -- (a notation of the article for a sign, where the formula does not say which operation comes first, `Notation.rewriteSign`: only of
    -- arguments that the notation is for)
    if let .app (.id h) [m] := m0 then
      if h == w!"\\@order" then
        let _ ← term f sc none m
        fail E.final w!"an operation sign of the article stands beside another operation or a product here, and the formula does not say which is applied first: write parentheses, $(x+y)\\oplus z$ or $x+(y\\oplus z)$, $(2x)\\star y$ or $2(x\\star y)$"
      -- (marks of the formula parser: `Math.besideSums`, and `Math.linked` where the chain is no statement of its own)
      if Math.besideMarks.contains h then return ← term f sc pf m
      if h == w!"@more" then
        fail E.final w!"a chain of the signs $\\iff$ or $\\implies$ ($A\\iff B\\iff C$) is read where it is a statement of its own. In a condition, write its parts: $A\\iff B$ and $B\\iff C$"
      if h == w!"@mixedsigns" then
        fail E.final w!"the signs $\\iff$ and $\\implies$ stand in one formula, which does not say what they join: write parentheses, $(A\\implies B)\\iff C$, or two statements"
    -- (a value in words, `the length of $P$`)
    if let some r ← wordValue (member f) (term f) sc m0 then return r
    -- (a product of two types of the article, a pair, a component)
    if let some r ← prodCatTerm (term f) sc pf m0 then return r
    if let some r ← productTerm (term f) sc pf m0 then return r
    -- (a tensor product of two modules, a pure tensor)
    if let some r ← tensorTerm (term f) sc pf m0 then return r
    -- (the tensor product of objects and morphisms of a monoidal category, the whiskerings)
    if let some r ← monoidalTensorTerm (term f) sc pf m0 then return r
    -- (the disjoint union of a family of subsets, `$\bigsqcup_{i\in I}A_i$`, where the scope
    -- has bound it, `Doc.newSigma`: all of it)
    if let some (a, i) := sigmaParts m0 then
      if let some k ← sigmaIn sc a i then return (.lam (.tvar k) .tt .tt, .fn (.tvar k) .prop)
    -- (the category of the functors between two categories of the article, `\mathrm{Fun}(D,E)`)
    if let some r ← functorCatTerm (term f) sc pf m0 then return r
    -- (a type that the reading builds from a category or an object, `$\mathrm{Arr}(C)$`, `builtTerm`)
    if let some r ← builtTerm sc m0 then return r
    -- (and one that it builds from several, `$\mathrm{Comma}(F,G)$`, or from such a type)
    if let some r ← builtTermN (term f) sc pf m0 then return r
    -- `Q(\nu)` for the `Q` of `there is $Q=Q(\nu)$`
    let m : MT ← match m0 with
      | .app h args =>
        match namedNumber (← get).aliases h args, args with
        | some (.value v), _ => pure v
        | some .factor, [a] => return ← term f sc pf (.mul h a)
        -- (`Q(3)` for the `Q` of `Q(\nu)`: a number, not a function of `\nu`)
        | some _, _ =>
          fail E.finding ((symKey h).getD [] ++ w!" is a number chosen for each value of the variables its name lists, not a function of them: write it with the same variables, or define the function")
        | none, _ => pure m0
      | _ => pure m0
    -- `R` for `R(C)`, after `a copula $C$ with maximal correlation $R=R(C)$`: the letter
    -- alone is the value, and before parentheses other than its own arguments a factor
    let stA ← get
    -- `(a_n^2)`, `(a_n+b_n)`: the sequence of these terms, `0` at the numbers that are no
    -- natural numbers (as the sequences of the article)
    let abbr (n : Codes) : Option (List Codes) :=
      if (lookupLocal sc n).isSome then none else
      (stA.abbrevs.find? fun (e, k, _) => k == n && (e == stA.curEnv || stA.curProved == some e)).map (·.2.2)
    match m with
    | .id n =>
      if let some ks := abbr n then return ← term f sc pf (.app (.id n) (ks.map MT.id))
    | .app (.id n) [a] =>
      if let some ks := abbr n then
        if ks.map some != [symKey a] then
          -- (an argument of the function's own kind, which is not a number, is an
          -- argument: `R(M_r)` beside `R(2+R)`)
          let st0 ← get
          let aty ← tryCatch (do let r ← term f sc pf a; pure (some r.2)) (fun _ => pure none)
          set st0
          let domTy : Option Ty := match ← lookupGlob n with
            | some (_, g) => match g.ty with | .fn d _ => some d | _ => none
            | none => none
          let ivs := (← get).vocab.intervals
          let isArg := match aty, domTy with
            | some t, some d => t == d && t != .real && !ivs.any (·.ty == t)
            | _, _ => false
          if !isArg then return ← term f sc pf (.mul (.id n) a)
    | _ => pure ()
    -- `\overline{z+w}`: the decoration of a term of a vocabulary's type, its method (the
    -- conjugate of a complex number)
    if let .app (.id d) [a] := m then
      if d == w!"\\overline" || d == w!"\\bar" then
        if (lookupLocal sc d).isNone && (← lookupGlob d).isNone then
          let (t, ty) ← term f sc pf a
          -- (of a type of the vocabulary, or of a subset of a type that the article binds:
          -- `\overline{A}`, the closure in a topological space)
          let setOfBound := match ty with | .fn (.tvar _) .prop => true | _ => false
          if (← ownTy ty) || setOfBound then
            if (← method ty (.decor d)).isSome then return ← callMethod ty (.decor d) [t]
          fail E.finding (w!"a bar over a term is read as the conjugate of a complex number (the field complex) or as the closure of a subset of a topological space (the field types), and this term is neither")
    -- `A\to L` as `v\to c`, `A\sim B`, `A=o(B)` (the marker `@tendsAs` of the grammar): the
    -- limit exists and is `L`. As a statement it says that the limit exists (a hypothesis needs
    -- no side condition); the terms of a sequence converge, as `a_n\to L` without `as`
    if let .app (.id tn) [.limit v c body, l] := m then
      if tn == w!"@tendsAs" then
        let plain : MT := .chain (.limit v c body) [(.eq, l)]
        if isInfty true l || isInfty false l then return ← term f sc pf plain
        if isIndex (← get) v && isInfty true c then
          return ← term f sc pf (.app (.id w!"@tendsto") [.limit v c body, l])
        let st0 ← get
        -- (a limit of real numbers; else, as `\lim_{v\to c}A=L` is read: of the elements of a
        -- type, the convergence of the vocabulary)
        match ← tryCatch (some <$> term f sc pf (.limit v c body)) (fun _ => pure none) with
        | some (.guard conv e, ty) =>
          let lt ← term f sc pf l
          return (.and conv (← relTm .eq (e, ty) lt), .prop)
        | _ =>
          set st0
          return ← term f sc pf plain
    -- (`a=\lim_{n\to\infty}a_n` with no number `a`)
    if let .chain (.id ln) [(.eq, .limit _ _ _)] := m then
      if ← limitOfOwnLetter sc (.id ln) then fail E.undefined ln
    -- `a_n\to L` (the marker `@tendsto` of the grammar): for every `ε>0` the terms from some
    -- index on are within `ε` of `L` (as `converging to $L$`; no limit need exist beforehand)
    if let .app (.id tn) [.limit v c body, l] := m then
      if tn == w!"@tendsto" then
        -- (`1/a_n\to\infty`, `a_n\to-\infty`: the terms tend to infinity, as
        -- `\lim_{n\to\infty}1/a_n=\infty` is read)
        if isInfty true l || isInfty false l then return ← term f sc pf (.chain (.limit v c body) [(.eq, l)])
        if (lookupLocal sc v).isSome then fail E.shadow v
        -- (`a_n\to a` with no number `a`: the letter of the sequence alone is a number that
        -- nothing defines, bound where the sentence binds such letters)
        if ← limitOfOwnLetter sc l then
          if let .id ln := l then fail E.undefined ln
        -- (the terms are elements of a type that the article binds, `x_n\to a` in a space: the
        -- convergence of the vocabulary for the sequence of these terms and the point)
        let stT ← get
        let typed ← tryCatch (do
            let (bt, bty) ← term f ((v, .real) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body
            match bty with
            | .tvar k => pure (some (bt, bty, k))
            | _ => pure none) fun _ => pure none
        set stT
        if let some (_, bty, k) := typed then
          let some (c, _) ← method bty (.fn w!"@tendsto")
            | fail E.finding (w!"the terms of this sequence are elements of " ++ (← tyName bty) ++ w!", which was bound without a topology: bind it as a topological space or a metric space")
          let (bt, _) ← term f ((v, .real) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body
          let (lt, lty) ← term f sc pf l
          let lt ← if lty == bty then pure lt else
            match lt with
            | .num _ => numeralAt lt k
            | _ => fail E.finding (w!"the limit of a sequence in " ++ (← tyName bty) ++ w!" is an element of it")
          -- (the sequence itself where the terms are its own, `x_n`; otherwise the function of
          -- the index, meant at the natural numbers)
          let fn : Tm := .lam .real (.app (.prim .isNat) (.loc 0)) bt
          let own (g : Tm) : Tm := if (Tm.shift 1 0 (Tm.subst (.num 0) 0 g)) == g then Tm.subst (.num 0) 0 g else fn
          let seq : Tm := match bt with
            | .app g (.loc 0) => own g
            | .guard _ (.app g (.loc 0)) => own g
            | _ => fn
          return (.app (.app c seq) lt, .prop)
        -- (`L` outside, `ε` `loc 0`; then `N`, then the index)
        let lv ← asReal (← term f sc pf l)
        let sc3 : Scope := (v, .real) :: (w!"@N", .real) :: (w!"@e", .real) :: sc
        let b ← asReal (← term f sc3 (pf.map fun (s, t) => (shift 3 0 s, t)) body)
        let idx := Tm.and (.app (.prim .isNat) (.loc 0)) (.le (.loc 1) (.loc 0))
        let close := Tm.lt (.abs (.sub b (shift 3 0 lv))) (.loc 2)
        return (.all .real (.imp (.lt (.num 0) (.loc 0))
          (.ex .real (.all .real (.imp idx (definedAnd b close)))))
          , .prop)
    -- `A=O(B)` as `v\to c` (the marker `@bigO` of the grammar): there are `C` and a punctured
    -- neighbourhood of `c` (for `c=\infty`, a bound `N`; an index runs through the natural
    -- numbers) at whose points `A` and `B` are defined and `|A|\le C|B|`
    if let .app (.id tn) [.limit v c body, g] := m then
      if tn == w!"@bigO" then
        if (lookupLocal sc v).isSome then fail E.shadow v
        if (lookupLocal sc [79]).isSome || (← lookupGlob [79]).isSome then fail E.unsupported
        let up := isInfty true c
        let down := isInfty false c
        -- (`C` outside, then the nearness `d` (or the bound `N`), then `v`)
        let sc3 : Scope := (v, .real) :: (w!"@d", .real) :: (w!"@C", .real) :: sc
        let pf3 := pf.map fun (s, t) => (shift 3 0 s, t)
        let a ← asReal (← term f sc3 pf3 body)
        let b ← asReal (← term f sc3 pf3 g)
        let near ← if up then
            pure (if isIndex (← get) v then Tm.and (.app (.prim .isNat) (.loc 0)) (.le (.loc 1) (.loc 0))
              else Tm.le (.loc 1) (.loc 0))
          else if down then pure (Tm.le (.loc 0) (.loc 1))
          else do
            let a' ← asReal (← term f sc3 pf3 c)
            pure (conjAll ((← nearDomain f sc3 v a' (.tuple [body, g])) ++ [Tm.lt (.num 0) (.abs (.sub (.loc 0) a')), Tm.lt (.abs (.sub (.loc 0) a')) (.loc 1)]))
        let eventually := Tm.all .real (.imp near (definedAnd a (definedAnd b (.le (.abs a) (.mul (.loc 2) (.abs b))))))
        let body := if up || down then eventually else Tm.and (.lt (.num 0) (.loc 0)) eventually
        return (.ex .real (.ex .real body), .prop)
    -- `C(D)`, `C^1(D)` (where the article defines no `C`): the real functions continuous
    -- (continuously differentiable) on the set `D`
    -- (`C^1([0,1])` is read as a product: the same)
    let m := match m with
      | .mul (.sup (.id c) (.num 1)) d => if c == [67] then MT.app (.sup (.id c) (.num 1)) [d] else m
      | _ => m
    if let .app h [d] := m then
      let k? : Option Nat := match h with
        | .id c => if c == [67] then some 0 else none
        | .sup (.id c) (.num 1) => if c == [67] then some 1 else none
        | _ => none
      if let some k := k? then
        if (lookupLocal sc [67]).isNone && (← lookupGlob [67]).isNone then
          -- (`[0,1]` a type of a field: its functions, with the field's `continuous`)
          if let some iv ← intervalType d then
            let fty : Ty := .fn iv.ty .real
            let some md := (← get).vocab.mods.find? (fun md => md.phrase == [.w w!"continuous"] && md.ty == fty && !md.onDomain)
              | fail E.unsupported
            if k != 0 then fail E.unsupported
            return (md.pred, .fn fty .prop)
          let (dt, dty) ← term f sc pf d
          if dty == .fn .real .prop then
            let prop : Prim := if k == 0 then .continuousOn else .fnProp .contDiff
            return (.lam Ty.rfun .tt (.app (.app (.prim prop) (.loc 0)) (shift 1 0 dt)), .fn Ty.rfun .prop)
    -- `@family(@A, a, b, …)`, `@familyseq(@A, x, lo, hi)` (of the grammar, for `$v_1,\ldots,v_n$
    -- are linearly independent`): the terms are distinct, and their set has the vocabulary's
    -- adjective `A` of sets of their type
    if let .app (.id fn) (.id adj :: xs) := m then
      if fn == w!"@family" || fn == w!"@familyseq" then
        let words : Phrase := ((adj.drop 1).splitOn 32).map PItem.w
        let adjOf (et : Ty) : M Tm := do
          let V := (← get).vocab
          match V.mods.find? (fun md => md.phrase == words && md.ty == .fn et .prop && !md.onDomain) with
          | some md => pure md.pred
          | none => fail E.type
        if fn == w!"@familyseq" then
          let [x, lo, hi] := xs | fail E.unsupported
          let (xt, xty) ← term f sc pf x
          let .fn .real et := xty | fail E.type
          if !isBase et then fail E.type
          let l ← asReal (← term f sc pf lo)
          let h ← asReal (← term f sc pf hi)
          let range (i : Tm) (k : Nat) : Tm := .and (.app (.prim .isInt) i) (.and (.le (shift k 0 l) i) (.le i (shift k 0 h)))
          -- (the set: `a` `loc 1`, the index `loc 0`)
          let set : Tm := .lam et .tt (.ex .real (.and (range (.loc 0) 2) (.eq (.loc 1) (.app (shift 2 0 xt) (.loc 0)))))
          let distinct : Tm := .all .real (.all .real (.imp (.and (range (.loc 1) 2) (.and (range (.loc 0) 2) (.not (.eq (.loc 1) (.loc 0)))))
            (.not (.eq (.app (shift 2 0 xt) (.loc 1)) (.app (shift 2 0 xt) (.loc 0))))))
          return (.and distinct (.app (← adjOf et) set), .prop)
        else
          let ts ← xs.mapM (term f sc pf)
          let some et := ts.head?.map (·.2) | fail E.unsupported
          if !isBase et || !ts.all (·.2 == et) then fail E.type
          let eqs := ts.map fun (t, _) => Tm.eq (.loc 0) (shift 1 0 t)
          let set : Tm := .lam et .tt ((eqs.drop 1).foldl (fun acc e => Tm.or acc e) (eqs.headD (.not .tt)))
          let pairs := ts.zipIdx.flatMap fun (a, k) => (ts.drop (k + 1)).map fun b => Tm.not (.eq a.1 b.1)
          return (conjAll (pairs ++ [.app (← adjOf et) set]), .prop)
    -- `@familyof(@N, X, a, b, …)`, `@familyofseq(@N, X, x, lo, hi)` (of the grammar, for
    -- `$v_1,\ldots,v_n$ span $V$`): the set of the terms is an object of the vocabulary's noun
    -- `N` of sets with the complement `X` (`spanning set of $V$`)
    if let .app (.id fn) (.id nounKey :: x :: xs) := m then
      if fn == w!"@familyof" || fn == w!"@familyofseq" then
        let words : Phrase := ((nounKey.drop 1).splitOn 32).map PItem.w
        let V := (← get).vocab
        let (xt, xty) ← term f sc pf x
        let some n := V.nouns.find? (fun n => n.sing == words && (match n.arg with | some (_, aty, _) => aty == xty | none => false))
          | fail E.type
        let some (_, _, rel) := n.arg | fail E.type
        let .fn et .prop := n.ty | fail E.type
        let set ← if fn == w!"@familyofseq" then do
            let [y, lo, hi] := xs | fail E.unsupported
            let (yt, yty) ← term f sc pf y
            if yty != .fn .real et then fail E.type
            let l ← asReal (← term f sc pf lo)
            let h ← asReal (← term f sc pf hi)
            let range (i : Tm) (k : Nat) : Tm := .and (.app (.prim .isInt) i) (.and (.le (shift k 0 l) i) (.le i (shift k 0 h)))
            pure (Tm.lam et .tt (.ex .real (.and (range (.loc 0) 2) (.eq (.loc 1) (.app (shift 2 0 yt) (.loc 0))))))
          else do
            let ts ← xs.mapM (term f sc pf)
            if ts.isEmpty || !ts.all (·.2 == et) then fail E.type
            let eqs := ts.map fun (t, _) => Tm.eq (.loc 0) (shift 1 0 t)
            pure (Tm.lam et .tt ((eqs.drop 1).foldl (fun acc e => Tm.or acc e) (eqs.headD (.not .tt))))
        let r := Tm.app (.app rel xt) set
        return (if n.pred == .lam n.ty .tt .tt then r else .and (.app n.pred set) r, .prop)
    -- `a_n\sim b_n`, where no relation `\sim` is in force and the index `n` is not bound:
    -- `a_n\sim b_n` as `n\to\infty`, the limit of `a_n/b_n` is `1` (where this is not read,
    -- `\sim` is a relation, or gives a distribution)
    if let .chain x [(.sim, y)] := m then
      if let some v := Grammar.seqLimitMT.seqIndex 12 x then
        if (lookupLocal sc v).isNone && (lookupLocal sc w!"\\sim").isNone && (← lookupGlob w!"\\sim").isNone then
          let st0 ← get
          let r ← tryCatch (some <$> term f sc pf (.chain (.limit v (.id w!"\\infty") (.frac x y)) [(.eq, .num 1)]))
            fun _ => do set st0; pure none
          if let some r := r then return r
    -- the notation of the field `hilbert`
    if let some r ← opTerm (term f) f sc pf m then return r
    -- expectations, probabilities, variances of random variables
    if let some r ← probTerm (term f) f sc pf m then return r
    -- (`\sum a_n` without bounds: read only where the start does not matter)
    if let .app (.id k) _ := m then
      if k == w!"@sumall" then fail E.finding sumAllMsg
    -- `\sum_{d\mid n} e`, `\prod_{d\mid n} e`: over the positive divisors of a positive integer
    -- `n`, the terms at the integers from `1` to `n` that divide it
    if let .app (.id k) [nm, .mapsto (.id v) body] := m then
      if k == w!"@sumdiv" || k == w!"@proddiv" then
        if (lookupLocal sc v).isSome then fail E.shadow v
        let nt ← asReal (← term f sc none nm)
        let isInt (t : Tm) : Tm := .app (.prim .isInt) t
        let sc' : Scope := (v, Ty.real) :: sc
        let b ← asReal (← term f sc' (pf.map fun (s, t) => (shift 1 0 s, t)) body)
        let n1 := shift 1 0 nt
        let lam := Tm.lam .real (.and (isInt (.loc 0)) (.and (.le (.num 1) (.loc 0)) (.le (.loc 0) n1)))
          (.cases (dvdTm (.loc 0) n1) b (.num (if k == w!"@sumdiv" then 0 else 1)))
        let p : Prim := if k == w!"@sumdiv" then .finSum else .finProd
        return (.guard (.and (isInt nt) (.lt (.num 0) nt)) (.app (.app (.app (.prim p) (.num 1)) nt) lam), .real)
    -- `\sum_{x\in A} e`, `\prod_{x\in A} e`: over the elements of a finite set `A` of real
    -- numbers; `e` has to be defined at each of them, and `A` finite (an infinite set has no sum)
    -- (`\sum_{1\le i<j\le n} e`: over all the letters between the bounds, one sum inside the other, `Math.orderedSum`)
    if let .app (.id k) [dom, .mapsto p body, .num n] := m then
      if k == w!"@sumin" || k == w!"@prodin" then
        let sums : MT := .app (.id k) [dom, .mapsto p body]
        notAgain sc (if k == w!"@sumin" then w!"sum" else w!"product") (if k == w!"@sumin" then w!"\\sum" else w!"\\prod") (lettersUnder true n sums).1
        return ← term f sc pf sums
    if let .app (.id k) [dom, .mapsto (.id v) body] := m then
      if k == w!"@sumin" || k == w!"@prodin" then
        if (lookupLocal sc v).isSome then fail E.shadow v
        if let .setOf (.id _) _ conds := dom then notStray sc (if k == w!"@sumin" then w!"under the sum" else w!"under the product") [v] conds [body]
        -- (over a set that a map of the result is on, `\sum_{R\in\mathcal{G}}g(R)` for
        -- `g\colon\mathcal{G}\to\mathbb{R}`: over the elements of its domain, as `Let
        -- $R\in\mathcal{G}$.` binds one)
        if let .id a := dom then
          let name : Codes := 92 :: (w!"@S" ++ a)
          let envB : List BindInfo := (← get).envBinders
          let found : Option Nat := (sc.findSome? fun ((n, t) : Local) => match t with
              | .kind j => if n == name then some j else none
              | _ => none).orElse fun _ => envB.findSome? fun (b : BindInfo) => match b.ty with
              | .kind j => if b.name == name then some j else none
              | _ => none
          if let some j := found then
            let et : Ty := .tvar j
            if (← method (.fn et .prop) (.fn k)).isSome then
              let b ← asReal (← term f ((v, et) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body)
              return ← callMethod (.fn et .prop) (.fn k) [.lam et .tt .tt, .lam et .tt b]
        let (s, sty) ← term f sc none dom
        -- (over a set of elements of a type with this notation, such as a type that the article
        -- binds: the vocabulary's sum of real numbers over a finite set)
        if let .fn et .prop := sty then
          if et != .real && (← method sty (.fn k)).isSome then
            let sc' : Scope := (v, et) :: sc
            let b ← asReal (← term f sc' (pf.map fun (s, t) => (shift 1 0 s, t)) body)
            return ← callMethod sty (.fn k) [s, .lam et (.app (shift 1 0 s) (.loc 0)) b]
        if sty != .fn .real .prop then
          fail E.finding (w!"a sum or a product over the elements of a set is read for a finite set of real numbers, or of elements of a type that the article binds (with real numbers as its terms)")
        let sc' : Scope := (v, Ty.real) :: sc
        let b ← asReal (← term f sc' (pf.map fun (s, t) => (shift 1 0 s, t)) body)
        let lam := Tm.lam .real (.app (shift 1 0 s) (.loc 0)) b
        let finite := Tm.ex .real (.app (.app (.prim .cardIs) (shift 1 0 s)) (.loc 0))
        let p : Prim := if k == w!"@sumin" then .sumOn else .prodOn
        return (.guard finite (.app (.app (.prim p) s) lam), .real)
    -- (a numeral as an element of a type: `1_R`, and in a formula of numerals, `typedNumerals`)
    if let .sub (.num n) (.id r) := m then
      if let some (_, .kind k) := lookupLocal sc r then return (← numeralIn n k, .tvar k)
    if let .app (.id p) [.num n, .num k] := m then
      if p == numeralMark then return (← numeralAt (.num n) k, .tvar k)
    match m with
    | .num n => pure (.num n, .real)
    | .id n => do
      -- (a category of the vocabulary, `the category of topological spaces`: all its objects)
      if let some t ← categorySort sc n then return (.lam t .tt .tt, .fn t .prop)
      -- (`a_n\to a`: a sequence `(a_n)` and a number `a` of the same letter; the letter alone
      -- is the number)
      let st ← get
      let seqName := st.infSeqs.any fun (e, k) => k == n && (e == st.curEnv || st.curProved == some e)
      let hit ← if !seqName then pure (lookupLocal sc n) else
        match lookupLocalTy (· == .real) sc n with
        | some h => pure (some h)
        | none => if ← definedBeside sc n then pure none else pure (lookupLocal sc n)
      match hit with
      | some (i, t) =>
        match pf, t with
        | some (s, sty), .fn a b => if a == sty then pure (.app (.loc i) s, b) else pure (.loc i, t)
        -- (a type that the article binds, where a set is meant: all its elements)
        | _, .kind k => pure (.lam (.tvar k) .tt .tt, .fn (.tvar k) .prop)
        | _, _ => do
          -- (an element of the domain of a set, bound by `$a\in A$`: the object that it is)
          if let .tvar k := t then
            if let some (ci, s) ← domainOf k then return (.app (.constAt ci [.tvar k, s]) (.loc i), s)
          -- (a map between types that the article binds: the vocabulary's words about maps
          -- are read between its types)
          ensureMaps t
          pure (.loc i, t)
      | none =>
        match ← lookupGlob n with
        | some (i, g) => do
          -- a symbol with implicit parameters (`G` for `\sqrt{ab}`) takes them from the scope
          let (t, ty, doms) ← withImplicit sc i g
          match pf, ty with
          | some (s, sty), .fn a _ =>
            if a == sty then applyAll t ty doms [(s, sty)] else pure (t, ty)
          | _, _ => pure (t, ty)
        | none =>
          standardMeaning n
          -- a symbol of the vocabulary: a constant (`\mathrm{i}`), or all the elements
          -- of a type (`\mathbb{C}`)
          match (← get).vocab.symbols.find? (·.sym == n) with
          | some s => match s.const with
            | some i => pure (.const i, s.ty)
            | none => pure (.lam s.ty .tt .tt, .fn s.ty .prop)
          | none =>
          match builtinConst n with
          | some r => pure r
          | none =>
            -- `$\sin$`, `\exp\circ f`: a standard function itself, a real function
            if let some (h, .fn .real .real, _) := builtinFn n then
              if [w!"\\exp", w!"\\log", w!"\\sin", w!"\\cos", w!"\\tan"].contains n then
                return (.lam .real .tt (.app (shift 1 0 h) (.loc 0)), Ty.rfun)
            -- `\overline{z}`, `\bar z` of a variable of a vocabulary's type: its
            -- method for the decoration (the conjugate of a complex number)
            -- (a decoration that the article defines, `For $x\in X$ let $\bar{x}=…$.`, over a
            -- variable: the defined map at the variable)
            let accent := accentOf (Math.decorations.map fun d => [92] ++ d) n
            if let some (p, v) := accent then
              if (lookupLocal sc v).isSome && ((lookupLocal sc p).isSome || (← lookupGlob p).isSome) then
                return ← term f sc pf (.app (.id p) [.id v])
            let decor : Option (Codes × Codes) := accentOf [w!"\\overline", w!"\\bar"] n
            -- (`\overline{x_1}` in a finding, as the text writes it)
            let shown : Codes := (accent.map fun (p, v) => p ++ [123] ++ v ++ [125]).getD n
            match decor.bind fun (p, v) => (lookupLocal sc v).map (p, ·) with
            | some (p, i, t) =>
              if (← ownTy t) then callMethod t (.decor p) [.loc i] else fail E.undefined shown
            | none =>
              -- `e` alone, where nothing names it (as `e^x`): Euler's number `\exp(1)`
              if n == [101] then
                -- (among the elements of a group or a ring the letter is no number: the neutral element has to be named)
                let V := (← get).vocab
                if sc.any fun (_, t) => ofElements V t then
                  fail E.finding w!"$e$ is Euler's number where nothing says what it is, and this result is about the elements of a structure: say what $e$ is (Let $e$ be the identity element of $G$.), or write $1$; Euler's number is $\\exp(1)$"
                pure (.app (.prim (.realFn .exp)) (.num 1), .real)
              -- `i` alone, where nothing names it and the vocabulary has the imaginary unit
              -- `\mathrm{i}`: that unit (`e^{i\theta}`)
              else if n == [105] then
                match (← get).vocab.symbols.find? (·.sym == w!"\\mathrm{i}") with
                | some { const := some i, ty, .. } => pure (.const i, ty)
                | _ => fail E.undefined n
              else fail E.undefined shown
    -- (with an operand of a vocabulary's type, that type's method)
    | .add x y => do
      let a ← term f sc pf x; let b ← term f sc pf y
      -- (two real functions: their sum, value by value: `e_t+e_{1-t}`)
      if a.2 == Ty.rfun && b.2 == Ty.rfun then
        return (.lam .real .tt (.add (.app (shift 1 0 a.1) (.loc 0)) (.app (shift 1 0 b.1) (.loc 0))), Ty.rfun)
      -- (two objects of a type of the vocabulary that is not a base type and has a sum of its
      -- own: the sum `U+W` of two subspaces)
      if a.2 == b.2 && !isBase a.2 && a.2 != .real && (← method a.2 .add).isSome then
        return ← callMethod a.2 .add [a.1, b.1]
      if let some r ← pointwise Tm.add false a b then pure r else
      if (← ownTy a.2) || (← ownTy b.2) then arith .add a b
      else pure (.add (← asReal a) (← asReal b), .real)
    | .minus x y => do
      let a ← term f sc pf x; let b ← term f sc pf y
      if a.2 == Ty.rfun && b.2 == Ty.rfun then
        return (.lam .real .tt (.sub (.app (shift 1 0 a.1) (.loc 0)) (.app (shift 1 0 b.1) (.loc 0))), Ty.rfun)
      if let some r ← pointwise Tm.sub false a b then pure r else
      if (← ownTy a.2) || (← ownTy b.2) then arith .sub a b
      else pure (.sub (← asReal a) (← asReal b), .real)
    | .mul x y => do
      -- `\mathbb{E}X\,\mathbb{E}Y`: each expectation of the factor after it, the product of the
      -- two (the product as written groups `(\mathbb{E}X\,\mathbb{E})Y`)
      let expOps := [w!"E", w!"\\mathbb{E}", w!"\\operatorname{E}", w!"\\mathrm{E}"]
      let rec factors : Nat → MT → List MT
        | 0, m => [m]
        | k + 1, m => match m with
          | .mul a b => factors k a ++ factors k b
          | m => [m]
      let fs := factors 32 (.mul x y)
      let isE (m : MT) : Bool := match m with | .id n => expOps.contains n && (lookupLocal sc n).isNone | _ => false
      if (fs.dropLast.drop 1).any isE then
        let rec group : Nat → List MT → List MT
          | 0, ms => ms
          | _ + 1, [] => []
          | k + 1, a :: b :: rest => if isE a then MT.app a [b] :: group k rest else a :: group k (b :: rest)
          | _ + 1, [a] => [a]
        match group 32 fs with
        | g0 :: gs => if gs.length + 1 < fs.length then return ← term f sc pf (gs.foldl MT.mul g0)
        | [] => pure ()
      -- `\operatorname{rank} T`, `\operatorname{tr} A` without parentheses: the method of
      -- that name, where the article defines no such symbol
      -- (`\dim\operatorname{im}T`: the dimension of the image of `T`)
      if let .app (.id g) [.id n] := x then
        if (lookupLocal sc n).isNone && (← lookupGlob n).isNone && (← get).vocab.methods.any (·.op == .fn n) then
          let st0 ← get
          let r ← tryCatch (some <$> term f sc pf (.app (.id g) [.mul (.id n) y])) fun _ => pure none
          match r with
          | some v => return v
          | none => set st0
      if let .id n := x then
        if (lookupLocal sc n).isNone && (← lookupGlob n).isNone && (← get).vocab.methods.any (·.op == .fn n) then
          let st0 ← get
          let r ← tryCatch (do
              let a ← term f sc pf y
              if (← method a.2 (.fn n)).isSome then pure (some (← callMethod a.2 (.fn n) [a.1])) else pure none)
            fun _ => pure none
          match r with
          | some v => return v
          | none => set st0
      -- `\Phi^2(C)` for a symbol named `\Phi^2` (a letter with a numeral as superscript,
      -- which the article defined while the letter alone named nothing)
      let named ← match x with
        | .sup (.id k) (.num _) =>
          if (lookupLocal sc k).isSome then pure false else
          match symKey x with
          | some key => pure ((← lookupGlob key).any fun (_, g) => !g.family && g.ty != .real)
          | none => pure false
        | _ => pure false
      if named then return ← term f sc pf (.app x (match y with | .tuple as => as | a => [a]))
      -- (after a factor, `\frac4{15}\Phi^2(C)`: the product is read from the left)
      if let .mul a (.sup (.id k) (.num n)) := x then
        let key := (symKey (.sup (.id k) (.num n))).getD []
        if (lookupLocal sc k).isNone && ((← lookupGlob key).any fun (_, g) => !g.family && g.ty != .real) then
          return ← term f sc pf (.mul a (.app (.sup (.id k) (.num n)) (match y with | .tuple as => as | b => [b])))
      -- `\partial^I f(x,y)`
      match ← multiPartial f sc pf x y with
      | some r => pure r
      | none =>
      -- `\frac{\partial f}{\partial x}(x,y)`
      match fracDeriv x, y with
      | some dx, .tuple as => term f sc pf (match dx with
          | .mul op fn => .mul op (.app fn as)
          | _ => dx)
      | _, _ =>
      match derivOps 8 x with
      | some ops => do
        -- a partial derivative (or the Laplacian) of a function of several variables
        let (ops, tgt) := gatherDeriv 8 ops y
        let (hd, args) := match tgt with
          | .app h as => (h, some as)
          | t => (t, none)
        let (F, fty, doms) ← head f sc hd
        if doms.any (·.isSome) then fail E.unsupported
        -- a real function of numbers: real numbers, or elements of an interval type of
        -- the vocabulary (a function on the unit square)
        let (tys, res) := argTys fty
        if tys.isEmpty || res != .real then fail E.type
        let ivs ← tys.mapM intervalOf
        unless (tys.zip ivs).all (fun (t, iv) => t == .real || iv.isSome) do fail E.type
        let n := tys.length
        let allReal := ivs.all (·.isNone)
        let st ← get
        let params : List Codes := match F with
          | .glob i => (st.params.lookup i).getD []
          | _ => []
        let pos (i : MT) : M Nat := do
          match i with
          | .num k => if 1 ≤ k && k ≤ n then pure (k - 1) else fail E.type
          | .id v =>
            let fromArgs := args.bind fun as => as.findIdx? fun a => match a with
              | .id w => w == v
              | _ => false
            match fromArgs <|> params.idxOf? v with
            | some j => if j < n then pure j else fail E.type
            | none => fail E.undefined ([92, 112, 97, 114, 116, 105, 97, 108, 95] ++ v)
          | _ => fail E.unsupported
        -- the innermost operator applies first
        let mut D := F
        for op in ops.reverse do
          match op with
          | some i =>
            let j ← pos i
            D := if allReal then partialFn n j D else partialFnT tys ivs j D
          | none => if allReal then D := laplacianFn n D else fail E.unsupported
        match args with
        | some as => applyAll D fty [] (← as.mapM (term f sc pf))
        | none => pure (D, fty)
      | none => do
      -- (`(f+g)(x)`, `(f-1)(0)`, `(f+g)(x)^2`: the value of an expression of functions of a number)
      let arg : Option (MT × Option MT) := if !Math.compound x then none else match y with
        | .app (.id [64, 112, 97, 114, 101, 110]) [t] => some (t, none)
        | .sup (.app (.id [64, 112, 97, 114, 101, 110]) [t]) e => some (t, some e)
        | _ => none
      if let some (t, e) := arg then
        let st0 ← get
        let r ← tryCatch (some <$> valueAt f sc true x t) fun _ => pure none
        set st0
        if let some (v, true) := r then
          return ← term f sc pf (match e with | some e => .sup (.app (.id w!"@paren") [v]) e | none => v)
      let a ← term f sc pf x; let b ← term f sc pf y
      -- (`HK` of two sets of elements of a type that the article binds: the products of their
      -- elements, where the vocabulary has them; a set is said of no set)
      if let .fn (.tvar _) .prop := a.2 then
        if a.2 == b.2 && (← method a.2 .mul).isSome then
          if let some r ← idealProduct x y a b then return r
          return ← callMethod a.2 .mul [a.1, b.1]
      if let some r ← applyOp a b then return r
      -- (`Tv`, `(Tg)(x)`: a map of objects that are no numbers beside an object of its domain,
      -- where a product of the two has no meaning: its value there, as `T(v)`. A set or a
      -- relation beside an element, `Hg`, is no value)
      if let .fn d r := a.2 then
        let pred := match r with | .prop | .fn _ .prop | .fn _ (.fn _ .prop) => true | _ => false
        if d != .real && b.2 == d && !pred then
          return ← term f sc pf (.app x [y])
        -- (`ST` of two maps, the second into the domain of the first, where the values of the
        -- first have no product of their own: the composition, `STv` is `S(T(v))`)
        if d != .real && !pred && r != .real then
          if let .fn e d' := b.2 then
            if d' == d && (← method r .mul).isNone then
              return (.lam e .tt (.app (shift 1 0 a.1) (.app (shift 1 0 b.1) (.loc 0))), .fn e r)
      -- (`(f+g)c` is the product with the number `c`. What else stands after a function may be its argument or a factor, and `fg(2)` may
      -- be the value of `fg`)
      if let .fn d .real := a.2 then
        if b.2 == .real && (d == .real || (← intervalOf d).isSome) then
          let open_ : Bool ← match y with
            | .id _ | .num _ | .sub _ _ => pure false
            | .app h _ =>
              if Math.compound x then pure true else do
                let st0 ← get
                let r ← tryCatch (do pure ((← term f sc none h).2 == a.2)) fun _ => pure false
                set st0
                pure r
            | _ => pure (Math.compound x)
          if open_ then
            fail E.finding w!"a function before a number that can be its argument or a factor: the value of $f+g$ or $fg$ is read from $(f+g)(x)$, $(fg)(2)$ with a letter or a number in the parentheses, and else from $f(x+1)+g(x+1)$; a number that is a factor comes first ($2f$, $g(2)f$)"
      -- (two real functions, or a number and a real function: the product value by value,
      -- `pq` of two polynomials, `2p`)
      if (a.2 == Ty.rfun && b.2 == Ty.rfun) || (a.2 == Ty.rfun && b.2 == .real) || (a.2 == .real && b.2 == Ty.rfun) then
        let at0 (p : Tm × Ty) : Tm := if p.2 == Ty.rfun then .app (shift 1 0 p.1) (.loc 0) else shift 1 0 p.1
        return (.lam .real .tt (.mul (at0 a) (at0 b)), Ty.rfun)
      if let some r ← pointwise Tm.mul true a b then pure r else
      if (← ownTy a.2) || (← ownTy b.2) then arith .mul a b
      else pure (.mul (← asReal a) (← asReal b), .real)
    | .div x y | .frac x y => do
      -- (`$C/X$` of a category and an object: its slice category, where the scope has bound it,
      -- `sliceTerm`; `$X/C$`: the coslice category)
      if let .div _ _ := m then
        if let some r ← sliceTerm sc x y then return r
      match fracDeriv m with
      | some dm => term f sc pf dm
      | none => do
      -- (a quotient ring `\mathbb{Z}/p\mathbb{Z}` is not a set of real numbers)
      if let .id z := x then if z == w!"\\mathbb{Z}" then fail E.finding finiteField
      let a ← term f sc pf x; let b ← term f sc pf y
      -- (two objects of a type of the vocabulary that is not a base type and has a quotient of
      -- its own: `G/N`, `R/I`)
      if a.2 == b.2 && !isBase a.2 && a.2 != .real && (← method a.2 .div).isSome then
        return ← callMethod a.2 .div [a.1, b.1]
      -- (a function of points divided by a number)
      if (← pointFn a.2).isSome && (← pointFn b.2).isNone then
        if let some r ← pointwise Tm.div true a b then return r
      if (← ownTy a.2) || (← ownTy b.2) then arith .div a b
      else pure (.div (← asReal a) (← asReal b), .real)
    | .neg x => do
      let a ← term f sc pf x
      if let some r ← pointwise (fun u _ => Tm.neg u) true a (.num 0, .real) then pure r else
      if (← ownTy a.2) then callMethod a.2 .neg [a.1]
      else pure (.neg (← asReal a), .real)
    | .abs x => do
      let st ← get
      -- `|AB|` of two points: the vocabulary's distance between them
      if let .mul (.id a) (.id b) := x then
        if let (some (i, t), some (j, t')) := (lookupLocal sc a, lookupLocal sc b) then
          if t == t' && t != .real && (← method t (.fn w!"@dist")).isSome then
            return ← callMethod t (.fn w!"@dist") [.loc i, .loc j]
      match x with
      -- `|u(x,t)|`: the Euclidean norm of the value of a field
      | .app (.id n) _ =>
        if (st.fields.lookup n).isSome then do
          usualMeaning w!"|v|"
          match ← fieldAt f sc [] x with
          | [v] => pure (.abs v, .real)
          | vs => pure (.app (.app (.prim .rpow) (sumAll (vs.map fun v => Tm.mul v v))) (.div (.num 1) (.num 2)), .real)
        else do
          let (a, aty) ← term f sc pf x
          -- (`|A\cup B|`: the number of elements of a set)
          if aty != .fn .real .prop && ((← ownTy aty) || (← method aty .abs).isSome) then callMethod aty .abs [a] else barsTm a aty
      | _ => do
        -- `|A|` of a set: its number of elements
        unstatedCount x
        let (a, aty) ← term f sc pf x
        -- (of an element of a vocabulary's type: its method, the modulus of a
        -- complex number)
        if aty != .fn .real .prop && ((← ownTy aty) || (← method aty .abs).isSome) then callMethod aty .abs [a] else barsTm a aty
    | .minm [x, y] => do
      let a ← asReal (← term f sc pf x); let b ← asReal (← term f sc pf y)
      pure (.app (.app (.prim .min) a) b, .real)
    | .maxm [x, y] => do
      let a ← asReal (← term f sc pf x); let b ← asReal (← term f sc pf y)
      pure (.app (.app (.prim .max) a) b, .real)
    -- `\min\{a,b,c\}` is `\min\{\min\{a,b\},c\}`
    -- (`\max\{x_1,\dots,x_n\}`: the terms between the dots are written with their index)
    | .minm (x :: y :: z :: rest) => do
      if (y :: z :: rest).any dotsTerm then fail E.undefined w!"\\min\\dots"
      term f sc pf (.minm (.minm [x, y] :: z :: rest))
    | .maxm (x :: y :: z :: rest) => do
      if (y :: z :: rest).any dotsTerm then fail E.undefined w!"\\max\\dots"
      term f sc pf (.maxm (.maxm [x, y] :: z :: rest))
    -- `v(s-v)^2`: a number before parentheses is a factor, and the exponent is the factor's
    -- (`(v(s-v))^2`: the exponent is of what the parentheses hold, `Math.bracketed`)
    | .sup (.app (.id [64, 112, 97, 114, 101, 110]) [x]) e => supTerm f sc pf x e
    | .app (.id [64, 112, 97, 114, 101, 110]) [x] => term f sc pf x
    -- `$f\ge0$ on $D$`, `$f=g$ on $D$`: the relation between the values at every point of `D`; `$f\not\equiv0$ on $D$`
    | .app (.id [64, 111, 110]) [.lnot (.chain x [(.equiv, y)]), d] => do
      let (p, _) ← term f sc pf (.app (.id w!"@on") [.chain x [(.equiv, y)], d])
      pure (.not p, .prop)
    | .app (.id [64, 111, 110]) [.chain x rest, d] => do
      let ts ← (x :: rest.map (·.2)).mapM (term f sc none)
      let rels := rest.map (·.1)
      let isFn (t : Ty) : Bool := match t with
        | .fn _ .real => true
        | _ => false
      let some (.fn a _) := (ts.map (·.2)).find? isFn
        | fail E.finding w!"a relation is said to hold `on` a set where one of its sides is a function ($f\\ge0$ on $D$)"
      if !(ts.all fun t => t.2 == .fn a .real || t.2 == .real) then fail E.type
      if a != .real && (← intervalOf a).isNone then fail E.unsupported
      if !(rels.all fun r => [Rel.eq, .equiv, .lt, .le, .gt, .ge, .ne].contains r) then fail E.unsupported
      if rels.contains .ne then
        fail E.final w!"$f\\ne g$ on a set can say that the functions differ somewhere on it, or everywhere: write $f\\not\\equiv g$ on $D$, or $f(x)\\ne g(x)$ for all $x\\in D$"
      -- (`$f=x^2$ on $D$` names the function by its value: `$f(x)=x^2$ for all $x\in D$`)
      if rels.contains .eq && ts.any fun t => t.2 == .real && shift 1 0 t.1 != t.1 then
        fail E.finding w!"an equation of a function with a formula: write the function with its variable ($f(x)=x^2$ for all $x\\in D$)"
      -- (a range, `$f=g$ for $x>0$`, is about the points where the functions are defined: `Compile.rangeMark`)
      let (d, ofRange) : MT × Bool := match d with
        | .app (.id m) [s] => if m == w!"@range" then (s, true) else (d, false)
        | _ => (d, false)
      let sc' : Scope := (w!"@t", a) :: sc
      let own ← if ofRange then fnDomains (member f) sc' a 4096 (x :: rest.map (·.2)) [] else pure []
      let inside := conjAll (((own ++ [← member f sc' (.loc 0, a) d]).filter (· != .tt)).eraseDups)
      let body ← fnChain ts rels
      pure (.all a (if inside == .tt then body else .imp inside body), .prop)
    | .sup (.app h [a]) e => do
      -- (`n(n+1)!^2` is `n\cdot((n+1)!)^2`)
      let factor ← match h, a with
        | .id n, .app g [b] => do
          if n == w!"@factorial" && (← factorTy (fun m => do pure (← term f sc none m).2) sc g b) == some (some .real) then pure (some (n, g, b)) else pure none
        | _, _ => pure none
      if let some (n, g, b) := factor then term f sc pf (.mul g (.sup (.app (.id n) [Math.asFactor b]) e)) else
      -- (`C(n)^2` with a number `C`: of `n`, or of the number `C(n)`)
      let named : Option Codes ← match h with
        | .id n => match lookupLocal sc n with
          | some (_, t) => pure (if isSingle a && (namedNumber (← get).aliases h [a]).isNone && (← numTy t) then some n else none)
          | none => pure none
        | _ => pure none
      if let some n := named then fail E.finding (numberBefore n)
      -- (the bracket is one factor: `x(y(z+1))^2` is `x\cdot(y(z+1))^2`)
      let front ← factorTy (fun m => do pure (← term f sc none m).2) sc h a
      if front == some (some .real) then term f sc pf (.mul h (.sup (Math.asFactor a) e)) else
      -- (and an element of a type of the vocabulary or of the article: `x(y+1)^2` in a ring,
      -- `a(ba)^{-1}` in a group, `c(v+w)^2` for a scalar `c`)
      match ← (match front with | some t => pure t | none => elementHead sc 8 h) with
      | none => supTerm f sc pf (.app h [a]) e
      | some t => do
        let st0 ← get
        let at? ← tryCatch (do pure (some (← term f sc pf a).2)) (fun _ => pure none)
        set st0
        if ← multiplies t at? then term f sc pf (.mul h (.sup (Math.asFactor a) e))
        else supTerm f sc pf (.app h [a]) e
    | .sup b e => supTerm f sc pf b e
    | .hat x => do
      -- `\hat x` is a name of its own (`\hat{x}`), unless the article or its vocabulary
      -- defines `\widehat` as an operation (the Fourier transform, the survival copula)
      match ← lookupGlob w!"\\widehat", x with
      | none, .id v => term f sc pf (.id ([92] ++ w!"hat{" ++ v ++ [125]))
      | _, _ =>
      let (h, g) ← liftO (← lookupGlob w!"\\widehat") E.undefined w!"\\widehat"
      let a ← term f sc pf x
      applyAll (.glob h) g.ty g.doms [a]
    | .sub b i =>
      match b with
      | .app (.id nm) [x] => if nm == w!"@norm" then do usualMeaning nm; normTm f sc pf x (some i) else subTm f sc pf m b i
      | _ => subTm f sc pf m b i
    -- `\int_{[0,1]^2} e\,\mathrm{d}C(u,v)`: the integral of `e`, a function of the points
    -- `u`, `v` of an interval type of the vocabulary, against the probability measure whose
    -- distribution function is `C`. It is defined when `C` is a distribution function and
    -- `e`, which has to be defined at every point, is integrable for that measure
    -- `\mathbb{E}_C[e]`: the expectation of `e`, a function of the two sequences `U`, `V` of a
    -- sample of independent observations with the distribution function `C`; defined
    -- when `C` is a distribution function and `e` is integrable for the law of the sample
    | .app (.id [64, 115, 101, 120, 112]) [c, .mapsto (.tuple [.id u, .id v]) body] => do
      -- (the letters of the sample may stand for sequences already: they are bound anew)
      for x in [u, v] do
        match lookupLocal sc x with
        | some (_, .fn .real (.base _)) | none => pure ()
        | some _ => fail E.shadow x
      let (ct, cty) ← term f sc pf c
      let ivs := (← get).vocab.intervals
      -- `\mathbb{E}_\gamma[e]` for a coupling `γ` (a set function on the square): the integral
      -- of `e`, a function of the two coordinates `X` and `Z`, against `γ`; defined when
      -- `γ` is a probability measure and `e` is integrable for it
      if let some iv := ivs.find? fun iv => iv.couplingExp.isSome &&
          cty == .fn (.fn iv.ty (.fn iv.ty .prop)) .real then
        let (some ex, some ei) := (iv.couplingExp, iv.couplingInt) | fail E.unsupported
        for x in [w!"X", w!"Z"] do
          match lookupLocal sc x with
          | some (_, t) => if t != iv.ty then fail E.shadow x
          | none => pure ()
        let b ← asReal (← term f ((w!"Z", iv.ty) :: (w!"X", iv.ty) :: sc) (pf.map fun (s, t) => (shift 2 0 s, t)) body)
        let fn := Tm.lam iv.ty .tt (Tm.lam iv.ty .tt b)
        return (.guard (.app (.app (.const ei) ct) fn) (.app (.app (.const ex) ct) fn), .real)
      let iv ← liftO (ivs.find? fun iv => iv.sampleExp.isSome && cty == .fn iv.ty (.fn iv.ty .real)) E.finding
        w!"an expectation $\\mathbb{E}_C[\\ldots]$ is for a sample from a copula $C$, with the vocabulary of the unit square"
      let (some ex, some ei) := (iv.sampleExp, iv.sampleInt) | fail E.unsupported
      let seq := Ty.fn .real iv.ty
      let b ← asReal (← term f ((v, seq) :: (u, seq) :: sc) (pf.map fun (s, t) => (shift 2 0 s, t)) body)
      let fn := Tm.lam seq .tt (Tm.lam seq .tt b)
      pure (.guard (.app (.app (.const ei) ct) fn) (.app (.app (.const ex) ct) fn), .real)
    -- `\mathbb{E}[e]` and `φ almost surely` for the random pair of the result: the expectation
    -- of `e`, a function of the two random variables, for their joint law (defined when `e`
    -- is integrable), and `φ` at almost every value of the pair
    | .app (.id [64, 114, 101, 120, 112]) [body] => do
      let stR ← get
      let some (e, y, some z, _, _, _) := stR.randomPair | fail E.prose
      if !(e == stR.curEnv || stR.curProved == some e) then fail E.prose
      let some (li, .fn (.fn .real (.fn pt .prop)) .real) := lookupLocal sc w!"\\mathbb{P}" | fail E.prose
      let some iv := stR.vocab.intervals.find? fun iv => iv.ty == pt && iv.pairExp.isSome | fail E.prose
      let (some ex, some ei) := (iv.pairExp, iv.pairInt) | fail E.unsupported
      let b ← asReal (← term f ((z, pt) :: (y, .real) :: sc) (pf.map fun (s, t) => (shift 2 0 s, t)) body)
      let fn := Tm.lam .real .tt (Tm.lam pt .tt b)
      let law := Tm.loc li
      pure (.guard (.app (.app (.const ei) law) fn) (.app (.app (.const ex) law) fn), .real)
    | .app (.id [64, 114, 97, 101]) [body] => do
      let stR ← get
      let some (e, y, some z, _, _, _) := stR.randomPair | fail E.prose
      if !(e == stR.curEnv || stR.curProved == some e) then fail E.prose
      let some (li, .fn (.fn .real (.fn pt .prop)) .real) := lookupLocal sc w!"\\mathbb{P}" | fail E.prose
      let some iv := stR.vocab.intervals.find? fun iv => iv.ty == pt && iv.pairAe.isSome | fail E.prose
      let some ae := iv.pairAe | fail E.unsupported
      let p ← propOf f ((z, pt) :: (y, .real) :: sc) (pf.map fun (s, t) => (shift 2 0 s, t)) body
      pure (.app (.app (.const ae) (.loc li)) (Tm.lam .real .tt (Tm.lam pt .tt p)), .prop)
    -- `P_C(φ)`: the probability of a condition on the sample; defined when `C` is a
    -- distribution function and the condition has a probability
    | .app (.id [64, 115, 112, 114, 111, 98]) [c, .mapsto (.tuple [.id u, .id v]) body] => do
      -- (the letters of the sample may stand for sequences already: they are bound anew)
      for x in [u, v] do
        match lookupLocal sc x with
        | some (_, .fn .real (.base _)) | none => pure ()
        | some _ => fail E.shadow x
      let (ct, cty) ← term f sc pf c
      let ivs := (← get).vocab.intervals
      let iv ← liftO (ivs.find? fun iv => iv.sampleProb.isSome && cty == .fn iv.ty (.fn iv.ty .real)) E.finding
        w!"a probability $P_C(\\ldots)$ is for a sample from a copula $C$, with the vocabulary of the unit square"
      let (some pr, some pe) := (iv.sampleProb, iv.sampleEvent) | fail E.unsupported
      let seq := Ty.fn .real iv.ty
      let p ← propOf f ((v, seq) :: (u, seq) :: sc) (pf.map fun (s, t) => (shift 2 0 s, t)) body
      let fn := Tm.lam seq .tt (Tm.lam seq .tt p)
      pure (.guard (.app (.app (.const pe) ct) fn) (.app (.app (.const pr) ct) fn), .real)
    -- `On the event $φ$, we have $ψ$`: for all sequences `U`, `V` (the values of a sample),
    -- `φ` implies `ψ`
    | .app (.id [64, 115, 111, 110]) [.mapsto (.tuple [.id u, .id v]) body] => do
      for x in [u, v] do
        match lookupLocal sc x with
        | some (_, .fn .real (.base _)) | none => pure ()
        | some _ => fail E.shadow x
      let ivs := (← get).vocab.intervals
      let iv ← liftO (ivs.find? fun iv => iv.sampleProb.isSome) E.finding
        w!"`On the event …` is about a sample from a copula, with the vocabulary of the unit square"
      let seq := Ty.fn .real iv.ty
      let p ← propOf f ((v, seq) :: (u, seq) :: sc) (pf.map fun (s, t) => (shift 2 0 s, t)) body
      pure (.all seq (.all seq p), .prop)
    -- `C^{\ast k}`: the Markov power of order `k` of a copula `C` (a notion of the vocabulary
    -- of the unit square), for an integer `k ≥ 1`
    | .app (.id [64, 109, 112, 111, 119]) [c, k] => do
      let (ct, cty) ← term f sc pf c
      let ivs := (← get).vocab.intervals
      let iv ← liftO (ivs.find? fun iv => iv.markovPower.isSome && cty == .fn iv.ty (.fn iv.ty .real)) E.finding
        w!"a starred power ($C^{\\ast k}$) is the Markov power of a copula, with the vocabulary of the unit square"
      let some mp := iv.markovPower | fail E.unsupported
      let kt ← asReal (← term f sc pf k)
      let conds := [Tm.app (.prim .isNat) kt, Tm.le (.num 1) kt] ++
        (match iv.markovDom with | some p => [Tm.app p ct] | none => [])
      pure (.guard (conjAll conds) (.app (.app (.const mp) ct) kt), cty)
    | .app (.id [64, 105, 110, 116, 100]) [dom, c, .mapsto (.tuple vars) body] => do
      let names ← vars.mapM fun v => match v with | .id n => pure n | _ => fail E.unsupported
      let (ct, cty) ← term f sc pf c
      let iv ← match dom with
        | .sup d (.num 2) => liftO (← intervalType d) E.unsupported
        -- (`\int e\,\mathrm{d}C(u,v)`: over the domain of `C`)
        | .id n =>
          if n != w!"@whole" then fail E.unsupported else
          liftO ((← get).vocab.intervals.find? fun iv => iv.integral2.isSome && cty == .fn iv.ty (.fn iv.ty .real))
            E.finding w!"an integral against a distribution function is over the unit square: $\\int_{[0,1]^2} f(u,v)\\,\\mathrm{d}C(u,v)$"
        | _ => fail E.finding w!"an integral against a distribution function is over the unit square: $\\int_{[0,1]^2} f(u,v)\\,\\mathrm{d}C(u,v)$"
      let (some i2, some ib2) := (iv.integral2, iv.integrable2) | fail E.unsupported
      if names.length != 2 then fail E.unsupported
      for v in names do if (lookupLocal sc v).isSome then fail E.shadow v
      if cty != .fn iv.ty (.fn iv.ty .real) then fail E.type
      let sc' : Scope := (names.reverse.map fun nm => (nm, iv.ty)) ++ sc
      let b ← asReal (← term f sc' (pf.map fun (s, t) => (shift 2 0 s, t)) body)
      -- (the integrand has to be defined at almost every point, for the measure of `C`:
      -- `\Phi_{\mathrm N}^{-1}(u)` has no value at `u=0`, a set of measure zero)
      let d := Tm.defined b
      let fn := Tm.lam iv.ty .tt (Tm.lam iv.ty d b)
      let ae ← if d == .tt then pure Tm.tt else do
        let aeC ← liftO iv.ae2 E.finding w!"the integrand of an integral against a distribution function has to be defined at every point"
        pure (Tm.app (.app (.const aeC) ct) (Tm.lam iv.ty .tt (Tm.lam iv.ty .tt d)))
      pure (.guard (Tm.mkAnd (.app (.app (.const ib2) ct) fn) ae) (.app (.app (.const i2) ct) fn), .real)
    | .app (.sup (.sub (.id k) (.id s)) (.neg (.num 1))) [a] => do
      -- `\Phi_{\mathrm N}^{-1}(a)`: the inverse of a function with a subscript in its name
      usualMeaning w!"^{-1}"
      let fn := (symKey (.sub (.id k) (.id s))).getD k
      let (i, g) ← liftO (← lookupGlob fn) E.undefined fn
      if g.family then fail E.unsupported fn
      match g.ty with
      | .fn dty cty => do
        let at_ ← term f sc pf a
        let a' ← coerce at_.1 at_.2 cty
        let fy ← applyAll (.glob i) g.ty g.doms [(.loc 0, dty)]
        let dom := match g.doms.head? with | some (some p) => [Tm.app p (.loc 0)] | _ => []
        pure (.the dty (conjAll (dom ++ [.eq fy.1 (shift 1 0 a')])), dty)
      | _ => fail E.type fn
    | .app (.sup (.id fn) (.neg (.num 1))) [a] => do
      usualMeaning w!"^{-1}"
      -- `\varphi^{-1}(U)` of a map of structures and a set: the type's method for the preimage
      if let some (i, t) := lookupLocal sc fn then
        if (← ownTy t) && (← method t (.fn w!"@preimage")).isSome then
          let (v, _) ← term f sc pf a
          return (← callMethod t (.fn w!"@preimage") [.loc i, v])
        -- (of a map between two types that the article binds and a set of elements of its
        -- codomain: Mathlib's preimage)
        if let .fn _ c := t then
          ensureMaps t
          if (← method t (.fn w!"@preimage")).isSome then
            let (v, vt) ← term f sc pf a
            if vt != .fn c .prop then
              fail E.finding (w!"$" ++ fn ++ w!"^{-1}(…)$ is the preimage of a set of elements of the codomain of $" ++ fn ++ w!"$: this is no such set")
            return (← callMethod t (.fn w!"@preimage") [.loc i, v])
      -- `f^{-1}(a)`: the element of the domain of `f` that `f` sends to `a`
      let (i, g) ← liftO (← lookupGlob fn) E.undefined fn
      match g.ty with
      | .fn dty cty => do
        let at_ ← term f sc pf a
        let a' ← coerce at_.1 at_.2 cty
        let fy ← applyAll (.glob i) g.ty g.doms [(.loc 0, dty)]
        let dom := match g.doms.head? with | some (some p) => [Tm.app p (.loc 0)] | _ => []
        pure (.the dty (conjAll (dom ++ [.eq fy.1 (shift 1 0 a')])), dty)
      | _ => fail E.type fn
    -- `xz(x+z)`: a number before parentheses is a factor, not a function
    | .app (.id n) [a] => do
      wholeNotation (member f) (fun m => term f sc none m) sc n [a]
      if n == w!"@norm" then do usualMeaning n; normTm f sc pf a none else
      -- `\pi(1-\cos t)`: the number `π` before parentheses is a factor (no function is
      -- named `\pi`)
      if n == w!"\\pi" && (lookupLocal sc n).isNone && (← lookupGlob n).isNone then do
        usualMeaning w!"\\pi("
        -- (`\pi(n)`, `\pi(100)`: nobody puts one number in parentheses for a product, and it can be the number of primes)
        if !(match a with | .add _ _ | .minus _ _ | .neg _ => true | _ => false) then
          fail E.finding w!"`$\\pi(x)$` with one number in the parentheses can be the number of primes up to $x$ or the product: write the product without them, `$\\pi x$`, or say what it is (Here $\\pi(x)$ denotes the number of primes up to $x$.)"
        term f sc pf (.mul (.id n) a) else
      -- `\mathbf 1\{φ\}`: the indicator of a condition, `1` where it holds and `0` elsewhere
      if n == w!"@ind" then do
        let c ← propOf f sc pf a
        pure (.cases c (.num 1) (.num 0), .real)
      else
      -- `n(n+1)!`: the factorial is the bracket's where `n(n+1)` is a product, as an exponent is
      let factor ← match a with
        | .app h [b] => do
          if n == w!"@factorial" && (← factorTy (fun m => do pure (← term f sc none m).2) sc h b) == some (some .real) then pure (some (h, b)) else pure none
        | _ => pure none
      if let some (h, b) := factor then term f sc pf (.mul h (.app (.id n) [Math.asFactor b])) else
      if n == w!"@card" then do
        unstatedCount a
        let (p, pty) ← term f sc pf a
        if pty == .fn .real .prop then pure (cardTm p, .real) else fail E.type
      else
      -- `\gcd(a,b)`
      if n == w!"\\gcd" && (lookupLocal sc n).isNone then
        match a with
        | .tuple [x, y] => do
          if (← lookupGlob n).isSome then fail E.unsupported
          standardMeaning n
          pure (gcdTm (← asReal (← term f sc pf x)) (← asReal (← term f sc pf y)), .real)
        | _ => fail E.undefined n
      else
      match lookupLocal sc n with
      | some (_, t) =>
        -- `Q(\nu)` with `Q` a number is a product or a name that says what it depends on
        let isNum ← numTy t
        if isNum && isSingle a then
          fail E.finding (numberBefore n)
        else if isNum then term f sc pf (.mul (.id n) a)
        -- an element of a vocabulary's type applied to a number (`\sigma(i)` for a
        -- permutation): the type's method for it
        else if (← ownTy t) && (← method t .call).isSome then do
          let some (i, _) := lookupLocal sc n | fail E.undefined n
          -- (the argument's type is the method's: a number, or an element of another type,
          -- `\varphi(g)` for a map of structures)
          let argTy : Ty := match ← method t .call with
            | some (_, .fn _ (.fn a' _)) => a'
            | _ => .real
          -- (a type with an application for arguments of several types, `F(X)` and `F(f)` of a
          -- functor, on an object and on a morphism: the one of the argument's type)
          let calls ← methodsOf t .call
          if calls.length > 1 then
            let st0 ← get
            match ← tryCatch (some <$> term f sc pf a) (fun _ => pure none) with
            | some (v, vt) =>
              match calls.find? (fun (_, cty) => match cty with | .fn _ (.fn a' _) => a' == vt | _ => false) with
              | some (c, cty) => return (Tm.app (.app c (.loc i)) v, resultTy 2 cty)
              | none => set st0
            | none => set st0
          -- (`\varphi(K)` of a set `K` of such elements: its image, the type's method)
          if argTy != .real then
            let (v, vt) ← term f sc pf a
            if vt == .fn argTy .prop then
              if (← method t (.fn w!"@image")).isSome then return (← callMethod t (.fn w!"@image") [.loc i, v])
          let x ← if argTy == .real then asReal (← term f sc pf a) else do
            let (v, vt) ← term f sc pf a
            coerce v vt argTy
          callMethod t .call [.loc i, x]
        else do
          let (h, hty, doms) ← head f sc (.id n)
          -- (`f(0)` for `f\colon\mathbb{R}^n\to\mathbb{R}`: at the zero vector)
          if let (.num 0, some d) := (a, sigDomain (← get) sc n) then
            if let some zs ← zeroIn (term f sc none) d hty then return ← applyAll h hty doms zs
          applyAll h hty doms [← term f sc pf a]
      | none => do
        -- a function the article does not define, of an element of a vocabulary's
        -- type: the type's method of that name (`\exp`, `\Re` of a complex number)
        if (← get).vocab.methods.any (·.op == .fn n) && (← lookupGlob n).isNone then
          let at_ ← term f sc pf a
          -- (also of a set of such elements, `\dim V` of a vector space)
          if (← ownTy at_.2) || (← method at_.2 (.fn n)).isSome then
            if (← method at_.2 (.fn n)).isSome then return (← callMethod at_.2 (.fn n) [at_.1])
          let (h, hty, doms) ← head f sc (.id n)
          return (← applyAll h hty doms [at_])
        let (h, hty, doms) ← head f sc (.id n)
        applyAll h hty doms [← term f sc pf a]
    -- `(f\circ g)(x)` is `f(g(x))`
    | .app (.app (.id op) [f', g']) args =>
      if op == w!"\\circ" then do
        let st0 ← get
        let r ← tryCatch (Except.ok <$> term f sc pf (.app f' [.app g' args])) fun e => pure (Except.error e)
        match r with
        | .ok v => pure v
        | .error e =>
          -- (of two natural transformations, `(\beta\circ\alpha)(X)`: the component of the composite;
          -- only in an article with a sort of functors, `genericAt`)
          let stE ← get
          if !(stE.genericAt.any fun t => !(twoArgCons t).isEmpty) && !(← anyFunctorCat) then throw e
          set st0
          let alt ← tryCatch (do
              let [a] := args | pure none
              let (c, cty) ← term f sc pf (.app (.id op) [f', g'])
              let (ta, tty) ← term f sc pf a
              componentAt c cty ta tty) fun _ => pure none
          match alt with
          | some v => pure v
          | none => do set stE; throw e
      else do
        let (h, hty, doms) ← head f sc (.app (.id op) [f', g'])
        let xs ← args.mapM (term f sc pf)
        applyAll h hty doms xs
    | .app hd args => do
      if let .id n := hd then wholeNotation (member f) (fun m => term f sc none m) sc n args
      -- `K[x]`: the vocabulary's ring of polynomials over `K` (the letter names no object)
      if let (.id op, [k, .id _]) := (hd, args) then
        if op == w!"@polyring" then
          let (kt, kty) ← term f sc none k
          return (← callMethod kty (.fn w!"@polyring") [kt])
      -- `d(x,y)` of two elements of a vocabulary's type, where the article defines no `d`:
      -- the type's method of that name (the distance of a metric space)
      if let (.id n, [a1, a2]) := (hd, args) then
        if (lookupLocal sc n).isNone && (← lookupGlob n).isNone && (← get).vocab.methods.any (·.op == .fn n) then
          let x ← term f sc pf a1
          let y ← term f sc pf a2
          if x.2 == y.2 && (← method x.2 (.fn n)).isSome then
            return (← callMethod x.2 (.fn n) [x.1, y.1])
          -- (a numeral beside an element of a type that the article binds, `d(x,0)`: the
          -- element of the type)
          let t := if x.2 == .real then y.2 else x.2
          if x.2 != y.2 && (x.2 == .real || y.2 == .real) && (match t with | .tvar _ => true | _ => false) &&
              (← method t (.fn n)).isSome then
            return (← callMethod t (.fn n) [← coerce x.1 x.2 t, ← coerce y.1 y.2 t])
      -- `the kernel of $\varphi$` (a notion subject): the notion of the vocabulary with these
      -- words and arguments, the types of the arguments deciding between several
      if let .id op := hd then
        if op == w!"@the" then
          let V := (← get).vocab
          let pat : List (Option Codes) := args.map fun m => match m with | .text w => some w | _ => none
          -- (`the complement of $A$` and `$A^c$` of a subset `A` of a space `X`)
          if let ([some a, some o, none], some m) := (pat, args.getLast?) then
            if a == w!"complement" && o == w!"of" then
              if let some v ← complementValue (term f sc none) m then return v
          let actual := args.filter fun m => match m with | .text _ => false | _ => true
          -- (`the complement of $A$ in $X$`: `X\setminus A`)
          if let ([some a, some o, none, some i, none], [m, x]) := (pat, actual) then
            if a == w!"complement" && o == w!"of" && i == w!"in" then return ← term f sc none (.app (.id w!"\\setminus") [x, m])
          let fitsPat (pat : List (Option Codes)) (n : Notion) : Bool := n.name.length == pat.length && (n.name.zip pat).all fun (it, p) =>
            match it, p with
            | .w w, some w' => Grammar.lower w == w'
            | .v, none => true
            | _, _ => false
          let fitsName := fitsPat pat
          let cands := (V.notions.filter fitsName).foldl (fun acc n => if acc.any (fun m => m.ty == n.ty && m.value == n.value) then acc else acc ++ [n]) []
          -- (`the closure of $A$`, of a subset `A` of `X`: the notion `closure of $v$ in $v$`, in
          -- the object of the complement of `A`)
          let inComplement : M (Option (Tm × Ty)) := do
            let candsIn := V.notions.filter (fitsPat (pat ++ [some w!"@in", none]))
            if candsIn.isEmpty then return none
            let [.id k] := actual | return none
            let st ← get
            let comp := (st.complements.find? (fun ((e, n, _) : Nat × Codes × List MTok) =>
                n == k && (e == st.curEnv || st.curProved == some e))).bind fun x => Grammar.readFormula x.2.2
            -- (or the set of its domain, `A\subseteq X`)
            let some cm := comp.orElse fun _ => (originOf st k).bind (·.inside) | return none
            let ts2 ← (actual ++ [cm]).mapM (term f sc pf)
            for n in candsIn do
              let st1 ← get
              match ← tryCatch (some <$> applyAll n.value n.ty n.doms ts2) (fun _ => pure none) with
              | some r => return some r
              | none => set st1
            return none
          -- (`the rank of the transpose of $A$`, where no notion has all these words: the inner
          -- notion, after `the` after a preposition, an argument of the outer one)
          if cands.isEmpty then
            -- (`the dimension of the kernel of $T$ plus the dimension of the image of $T$`: a sum
            -- (difference, product) of two notions)
            let ops := [(w!"plus", 0), (w!"minus", 1), (w!"times", 2)]
            let j? := (List.range args.length).find? fun i => match (args[i]? : Option MT), (args[i + 1]? : Option MT) with
              | some (.text o), some (.text t) => t == w!"the" && ops.any (·.1 == o)
              | _, _ => false
            -- (`the maximum degree of $G$ plus $1$`: a notion plus a formula at the end)
            let j? := j?.orElse fun _ => (List.range args.length).find? fun i => i + 2 == args.length && i > 0 &&
              (match (args[i]? : Option MT), (args[i + 1]? : Option MT) with
                | some (.text o), some m => ops.any (·.1 == o) && (match m with | .text _ => false | _ => true)
                | _, _ => false)
            if let some j := j? then
              let some (.text o) := (args[j]? : Option MT) | fail E.unsupported
              let l := MT.app (.id w!"@the") (args.take j)
              let r := match args.drop (j + 1) with
                | [m@(.num _)] | [m@(.id _)] | [m@(.frac _ _)] | [m@(.app _ _)] | [m@(.sup _ _)] | [m@(.sub _ _)] => m
                | _ => MT.app (.id w!"@the") (args.drop (j + 2))
              let e : MT := match (ops.find? (·.1 == o)).map (·.2) with
                | some 0 => .add l r
                | some 1 => .minus l r
                | _ => .mul l r
              let st1 ← get
              if let some res ← tryCatch (some <$> term f sc pf e) (fun _ => pure none) then return res
              set st1
            let preps := [w!"of", w!"between", w!"from", w!"in", w!"on", w!"at", w!"over", w!"to", w!"with", w!"by"]
            let i? := (List.range args.length).find? fun i => i > 0 && (match (args[i]? : Option MT), (args[i - 1]? : Option MT) with
              | some (.text t), some (.text p) => t == w!"the" && preps.contains p
              | _, _ => false)
            if let some i := i? then
              let inner := args.drop (i + 1)
              -- (an inner notion with an argument, or a function by its name, `the derivative
              -- of the sine function`)
              let namedFn := inner.length ≥ 2 && (match inner.getLast? with | some (.text w) => w == w!"function" | _ => false) &&
                inner.all fun m => match m with | .text _ => true | _ => false
              if (inner.head?.map fun m => match m with | .text _ => true | _ => false).getD false &&
                  (namedFn || inner.any (fun m => match m with | .text _ => false | _ => true)) then
                let st1 ← get
                if let some r ← tryCatch (some <$> term f sc pf (.app (.id w!"@the") (args.take i ++ [.app (.id w!"@the") inner])))
                    (fun _ => pure none) then
                  return r
                set st1
          -- (words that are no notion of the vocabulary: prose)
          if cands.isEmpty then
            if let some r ← inComplement then return r
            fail E.prose ((pat.filterMap id).intersperse [32]).flatten
          let ts ← actual.mapM (term f sc pf)
          let st0 ← get
          let fits ← cands.filterM fun n => do
            let ok ← tryCatch (do let _ ← applyAll n.value n.ty n.doms ts; pure true) fun _ => pure false
            set st0
            pure ok
          -- (of several, not one whose type has a tensor product that an earlier result
          -- built and that this sentence does not bind, `Doc.newTensor`: `the left inclusion of
          -- $a$` with `A\otimes_R B` here and `A\otimes_R A` in a result before)
          let fits ← if fits.length < 2 then pure fits else do
            let st1 ← get
            let inScope : List Nat := (sc.filterMap fun ((_, t) : Local) => match t with | .kind k => some k | _ => none) ++
              (st1.envBinders.filterMap fun b => match b.ty with | .kind k => some k | _ => none)
            let stale (k : Nat) : Bool := !inScope.contains k &&
              (match (st1.tyVars[k]?).map (·.1) with | some (92 :: 64 :: 84 :: _) => true | _ => false)
            let kept := fits.filter fun n => !(n.ty.tvars.any stale)
            pure (if kept.isEmpty then fits else kept)
          let words := (pat.filterMap id).intersperse [32]
          let valueOf (n : Notion) : M (Tm × Ty) := do
            match ← valueOnDomain (member f) (term f sc none) sc n (actual.zip ts) with
            | some v => pure v
            | none => applyAll n.value n.ty n.doms ts
          match fits with
          | [n] =>
            if let some why := kindNotSaid st0 words.flatten cands actual then fail E.stop why
            return (← valueOf n)
          | [] =>
            if let some r ← inComplement then return r
            fail E.noun words.flatten
          | _ =>
            -- (several fit: the one whose arguments have the types of the objects as they
            -- stand, `the order of $G$` of a group and not the orders of its elements)
            let rec domsOf : Nat → Ty → List Ty
              | 0, _ => []
              | k + 1, .fn d c => d :: domsOf k c
              | _ + 1, _ => []
            match fits.filter fun n => domsOf ts.length n.ty == ts.map (·.2) with
            | [n] => return (← valueOf n)
            | _ => fail E.ambiguous (words.flatten ++ w!" has several meanings")
      -- `\bigcap_n U_n`, `\bigcup_{n=1}^{\infty} A_n`: the elements in every (some) term of the
      -- sequence of sets at the integers `n` from the lower to the upper bound (the natural
      -- numbers for `\bigcap_n`)
      -- `\bigcup_{i\in I} A_i`, `\bigcap_{i\in I} A_i`: the elements in some (every) member
      -- of a family at the elements of a set or of a type of indices
      if let (.id op, [.id v, .text tx, dom, body]) := (hd, args) then
        if (op == w!"@bigcap" || op == w!"@bigcup") && tx == w!"in" then
          if (lookupLocal sc v).isSome then fail E.shadow v
          let stD ← get
          let tyIdx : Option Nat := match dom with
            | .id ix => if (lookupLocal sc ix).isSome then none else
              ((stD.envBinders ++ stD.fixed.map (·.2)).findSome? fun b =>
                match b.ty with | .kind n => if b.name == ix then some n else none | _ => none) <|>
              (stD.tyVars.zipIdx.filter fun e => e.1.1 == ix).getLast?.map (·.2)
            | _ => none
          let (it, cond?) ← match tyIdx with
            | some n => pure (Ty.tvar n, (none : Option Tm))
            | none => do
              let (dt, dty) ← term f sc none dom
              let .fn it .prop := dty | fail E.type
              pure (it, some dt)
          let (bt, bty) ← term f ((v, it) :: sc) none body
          let .fn x .prop := bty | fail E.type
          let inner := Tm.app (shift 1 1 bt) (.loc 1)
          return (.lam x .tt (match cond? with
            | none => if op == w!"@bigcap" then .all it inner else .ex it inner
            | some dt =>
              let cond := Tm.app (shift 2 0 dt) (.loc 0)
              if op == w!"@bigcap" then .all it (.imp cond inner) else .ex it (.and cond inner)), .fn x .prop)
      if let (.id op, [.id v, lo, hi, body]) := (hd, args) then
        if op == w!"@bigcap" || op == w!"@bigcup" then
          if (lookupLocal sc v).isSome then fail E.shadow v
          let hiInf := match hi with | .id h => h == w!"\\infty" | _ => false
          -- (`\bigcap_n U_n` of a sequence `(U_n)_{n\ge1}`: of its terms)
          let first ← match lo with | .num 0 => if hiInf then firstOfTerms sc v body else pure 0 | _ => pure 0
          let l ← asReal (← term f sc none (if first == 0 then lo else .num first))
          let h ← if hiInf then pure none else some <$> asReal (← term f sc none hi)
          let (bt, bty) ← term f ((v, .real) :: sc) none body
          let .fn x .prop := bty | fail E.type
          let lower : Tm := .and (.app (.prim .isInt) (.loc 0)) (.le (shift 1 0 l) (.loc 0))
          let idx : Tm := match h with
            | some h => .and lower (.le (.loc 0) (shift 1 0 h))
            | none => lower
          let inner := Tm.app (shift 1 1 bt) (.loc 1)
          let cond := shift 1 1 idx
          return (.lam x .tt (if op == w!"@bigcap" then .all .real (.imp cond inner) else .ex .real (.and cond inner)), .fn x .prop)
      match hd, args with
      -- `\limsup_{n\to\infty} a_n`, `\liminf_{x\to\infty} f(x)`: the number `L` such that, for
      -- every `ε>0`, the values beyond every `N` exceed `L-ε` somewhere and eventually stay
      -- below `L+ε` (for `\liminf`, the reverse); defined only when it exists. An index runs
      -- through the natural numbers
      | .id op, [.id v, a, body] =>
        if op == w!"@limsup" || op == w!"@liminf" then do
          if !isInfty true a then fail E.unsupported
          if (lookupLocal sc v).isSome then fail E.shadow v
          let sc' : Scope := (v, .real) :: (w!"@N", .real) :: (w!"@e", .real) :: (w!"@L", .real) :: sc
          let pf' := pf.map fun (s, t) => (shift 4 0 s, t)
          let e ← asReal (← term f sc' pf' body)
          let index : Bool ← if isIndex (← get) v || (← get).letters.contains v then pure (isIndex (← get) v) else atIndex sc v [body]
          let inDom := if index then Tm.app (.prim .isNat) (.loc 0) else .tt
          -- (`v` is `loc 0`, `N` `loc 1`, `ε` `loc 2`, `L` `loc 3`)
          let beyond := Tm.and inDom (.le (.loc 1) (.loc 0))
          let above := Tm.lt (.sub (.loc 3) (.loc 2)) e
          let below := Tm.lt e (.add (.loc 3) (.loc 2))
          let (often, eventually) := if op == w!"@limsup" then (above, below) else (below, above)
          let p := Tm.all .real (.imp (.lt (.num 0) (.loc 0)) (.and
            (.all .real (.ex .real (conjAll [beyond, definedAnd e often])))
            (.ex .real (.all .real (.imp beyond (definedAnd e eventually))))))
          pure (.the .real p, .real)
        -- `\angle ABC` of three points: the vocabulary's angle at `B`
        else if op == w!"\\angle" && (lookupLocal sc op).isNone && (← lookupGlob op).isNone then do
          let (pa, t) ← term f sc pf (.id v)
          let (pb, t') ← term f sc pf a
          let (pc, t'') ← term f sc pf body
          if t != t' || t != t'' then fail E.type
          callMethod t (.fn w!"\\angle") [pb, pa, pc]
        else do
          let (h, hty, doms) ← head f sc hd
          let xs ← args.mapM (term f sc pf)
          applyAll h hty doms xs
      -- `\gcd(a,b)`, unless the article defines `\gcd`
      | .id op, [x, y] =>
        -- (a display with a bound after it, `φ,\qquad x>0`: two formulas where its letters
        -- are bound; where the letter of the bound is not, the bound is the binder of the
        -- formula)
        if op == w!"@either" then do
          -- (the letters of the bound are not bound here: the bound binds them)
          let vs : List Codes := match y with
            | .quant _ vs _ _ => vs
            | _ => []
          let mut free := !vs.isEmpty
          for v in vs do
            if (lookupLocal sc v).isSome || (← lookupGlob v).isSome then free := false
          if free then term f sc pf y else
          let st0 ← get
          tryCatch (term f sc pf x) fun e => do
            if e.code != E.undefined then throw e
            set st0
            term f sc pf y
        else
        if op == w!"\\gcd" && (lookupLocal sc op).isNone && (← lookupGlob op).isNone then do
          standardMeaning op
          pure (gcdTm (← asReal (← term f sc pf x)) (← asReal (← term f sc pf y)), .real)
        else
        -- `\operatorname{lcm}(a,b)`, unless the article defines `lcm`
        if (op == w!"lcm" || op == w!"\\lcm") && (lookupLocal sc op).isNone && (← lookupGlob op).isNone then do
          standardMeaning op
          pure (lcmTm (← asReal (← term f sc pf x)) (← asReal (← term f sc pf y)), .real)
        else
        if op == w!"\\cup" || op == w!"\\times" || op == w!"\\cap" || op == w!"\\setminus" then setOp f sc pf op x y
        -- `U\oplus W`: the direct sum of a vocabulary's type of structures
        else if (op == w!"\\oplus" || op == w!"\\sqcup" || op == w!"\\sqcap") && (lookupLocal sc op).isNone && (← lookupGlob op).isNone then do
          -- (`a\sqcup b`, `a\sqcap b`: the join and the meet of two elements of a lattice)
          let (a', t) ← term f sc pf x
          let (b', t') ← term f sc pf y
          if t != t' then fail E.type
          -- (of two real numbers: the larger and the smaller, the join and the meet of the
          -- order of the real line)
          if t == .real && op != w!"\\oplus" then
            return (.app (.app (.prim (if op == w!"\\sqcup" then .max else .min)) a') b', .real)
          callMethod t (.fn op) [a', b']
        -- `G\circ F` of two objects of sorts that one constructor builds from two types, the
        -- target of the second the source of the first (functors `F\colon C\to D`, `G\colon
        -- D\to E`): the composition that the vocabulary writes for three types, of the sort of
        -- `C` and `E` (`ensureBuiltTriple`; only where the vocabulary has such a composition)
        else if op == w!"\\circ" && (lookupLocal sc op).isNone && (← lookupGlob op).isNone && (← (do
            let st ← get
            let r ← tryCatch (do
                let (_, t) ← term f sc pf x
                let (_, t') ← term f sc pf y
                match t, t' with
                | .tapp (.tapp (.tcon k) b) c, .tapp (.tapp (.tcon k') a) b' =>
                  -- (a category of the vocabulary that the article has named is one too, `ensureCategory`)
                  let named := (← get).vocab.tyClasses
                  let ok (u : Ty) : Bool := u.bound || named.any fun e => e.1 == u
                  pure (k == k' && b == b' && ok a && ok b && ok c && (← builtComposition k).isSome)
                | _, _ => pure false) fun _ => pure false
            set st
            pure r)) then do
          let (a', t) ← term f sc pf x
          let (b', t') ← term f sc pf y
          let (.tapp (.tapp (.tcon k) b) c, .tapp (.tapp _ a) _) := (t, t') | fail E.type
          let some cm ← builtComposition k | fail E.type
          ensureBuiltTriple k a b c
          let r : Ty := .tapp (.tapp (.tcon k) a) c
          -- (the composite is an object of the sort of `C` and `E`: the entries about it)
          ensureBuiltSort r
          -- (the composition is read where its constant finds its classes at the three types)
          if !((← get).vocab.methods.any fun m => m.ty == t && m.op == .fn w!"\\circ" && m.const == cm) then
            fail E.finding (w!"the composition of these two has no meaning: " ++ (← tyName a) ++ w!", " ++ (← tyName b) ++ w!" and " ++ (← tyName c) ++ w!" do not have what it needs")
          pure (.app (.app (.constAt cm [a, b, c]) a') b', r)
        -- `\psi\circ\varphi`: the composition of a vocabulary's type of maps
        else if op == w!"\\circ" && (← (do
            let (_, t) ← term f sc pf x
            pure ((← ownTy t) && (← method t (.fn w!"\\circ")).isSome))) then do
          let (a', t) ← term f sc pf x
          let (b', t') ← term f sc pf y
          let b'' ← coerce b' t' t
          callMethod t (.fn w!"\\circ") [a', b'']
        -- `g\circ f` of maps between types that the article binds (or between one and the
        -- numbers): `x ↦ g(f(x))`, where the codomain of `f` is the domain of `g`
        else if op == w!"\\circ" && (lookupLocal sc op).isNone && (← lookupGlob op).isNone && (← (do
            let st ← get
            let r ← tryCatch (do
                let (_, t) ← term f sc pf x
                let (_, t') ← term f sc pf y
                let el (u : Ty) : Bool := match u with | .real | .tvar _ => true | _ => false
                pure (match t, t' with
                  | .fn b c, .fn a b' => b == b' && el a && el b && el c && (a.bound || b.bound || c.bound)
                  | _, _ => false)) fun _ => pure false
            set st
            pure r)) then do
          let (a', t) ← term f sc pf x
          let (b', t') ← term f sc pf y
          match t, t' with
          | .fn _ c, .fn a _ => do
            ensureMaps (.fn a c)
            pure (.lam a .tt (.app (shift 1 0 a') (.app (shift 1 0 b') (.loc 0))), .fn a c)
          | _, _ => fail E.type
        -- `f\circ g` of real functions: `x ↦ f(g(x))`
        else if op == w!"\\circ" && (lookupLocal sc op).isNone && (← lookupGlob op).isNone && (← (do
            let st ← get
            let r ← tryCatch (do
                let (_, t) ← term f sc pf x
                let (_, t') ← term f sc pf y
                pure (t == .fn .real .real && t' == .fn .real .real)) fun _ => pure false
            set st
            pure r)) then do
          let (a', _) ← term f sc pf x
          let (b', _) ← term f sc pf y
          let inner := Tm.app (shift 1 0 b') (.loc 0)
          let body := Tm.app (shift 1 0 a') inner
          -- (the composition is a function on the points `t` of the domain of `g`, and `g(t)` is to lie in the domain of `f`: what the signature or the
          -- definition of `f` says of its points, and what its value asks, `0<t` of `\ln`)
          let v : Codes := w!"@t"
          let sc' : Scope := (v, .real) :: sc
          let st ← get
          let own := ((← fnDomains (member f) sc' .real 4096 [y] []).filter isSmaller).eraseDups
          let signed ← (do
            let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
            let sigOf (m : MT) : Option (MT × MT) := match m with
              | .id g => if (lookupLocal sc g).isNone then none else (st.sigDoms.find? fun (e, h, _, _) => h == g && here e).map (·.2.2)
              | _ => none
            -- (`$g\colon\mathbb{R}\to(0,\infty)$` and `$f\colon(0,\infty)\to\mathbb{R}$`: the text says it)
            if (match sigOf x, sigOf y with | some (d, _), some (_, c) => Math.sameTerm 64 d c | _, _ => false) then return []
            pure ((← fnDomains (member f) sc' .real 4096 [x] []).filter isSmaller))
          let (val, _) ← term f sc' none (.app x [.id v])
          set st
          let asks := ((signed ++ Tm.conjuncts (Tm.defined val)).eraseDups).map fun p => Tm.subst inner 0 (shift 1 1 p)
          let known := own.flatMap Tm.conjuncts
          let asks := asks.filter fun p => !(known.contains p)
          if asks.isEmpty then pure (.lam .real .tt body, .fn .real .real) else
          pure (.lam .real (conjAll own) (.guard (conjAll asks) body), .fn .real .real)
        else do
          let (h, hty, doms) ← head f sc hd
          let xs ← args.mapM (term f sc pf)
          applyAll h hty doms xs
      | _, _ => do
        let (h, hty, doms) ← head f sc hd
        let xs ← args.mapM (term f sc pf)
        applyAll h hty doms xs
    -- `\int_{\mathbb{R}^n} e\,dx` over a point `x` of `ℝⁿ` (its coordinates `x#1`, …):
    -- a description, undefined unless `e` is integrable
    | .int (.sup (.id r) (.num n)) (.id over) body v => do
      if r != w!"\\mathbb{R}" || over != w!"@over" || n < 2 || 8 < n then fail E.unsupported
      if (lookupLocal sc v).isSome then fail E.shadow v
      let names := (List.range n).map fun k => v ++ w!"#" ++ (Nat.toDigits 10 (k + 1)).map Char.toNat
      let sc' : Scope := (names.reverse.map fun nm => (nm, Ty.real)) ++ sc
      let b ← asReal (← term f sc' (pf.map fun (s, t) => (shift n 0 s, t)) body)
      let g := (List.range n).foldl (fun acc _ => Tm.lam .real .tt acc) b
      pure (.the .real (.app (.app (.prim (.integralN n)) (shift 1 0 g)) (.loc 0)), .real)
    | .int lo hi body v => do
      if (lookupLocal sc v).isSome then fail E.shadow v
      match ← intervalType (.interval lo hi) with
      -- over an interval that is a type of the vocabulary (`\int_0^1` in `unitsquare`): the
      -- integral of the type, over its elements; defined when the integrand is integrable
      | some iv =>
        let b ← asReal (← term f ((v, iv.ty) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body)
        -- the integrand has to be defined at almost every point of the interval: the
        -- condition, for almost every number `t` of the interval, at the element `⟨t⟩`
        let d := Tm.defined b
        let fn := Tm.lam iv.ty d b
        let inside := Tm.and (.le (.num iv.lo) (.loc 0)) (.le (.loc 0) (.num iv.hi))
        let ae := if d == .tt then Tm.tt else
          .app (.prim .ae) (.lam .real .tt (.imp inside
            (.app (.lam iv.ty .tt (shift 1 1 d)) (.guard inside (.app (.const iv.point) (.loc 0))))))
        pure (.guard (Tm.mkAnd (.app (.const iv.integrable) fn) ae) (.app (.const iv.integral) fn), .real)
      -- `\int_a^b e\,dx`: the oriented integral of a function of a real variable, which
      -- has to be meaningful between `a` and `b`; defined when it is integrable there
      | none =>
        -- `\int_{-\infty}^x e\,dt`, `\int_a^\infty e\,dt`, `\int_{-\infty}^\infty e\,dt`: the
        -- integral over the ray or the line, defined when `e` is defined at almost every
        -- point of it and integrable over it
        if isInfty false lo || isInfty true hi then
          let b ← asReal (← term f ((v, .real) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body)
          let lower ← if isInfty false lo then pure Tm.tt else do
            pure (Tm.le (shift 1 0 (← asReal (← term f sc pf lo))) (.loc 0))
          let upper ← if isInfty true hi then pure Tm.tt else do
            pure (Tm.le (.loc 0) (shift 1 0 (← asReal (← term f sc pf hi))))
          let within := Tm.mkAnd lower upper
          let d := Tm.defined b
          let set := Tm.lam .real .tt within
          let fn := Tm.lam .real (Tm.mkAnd within d) b
          let ae := if d == .tt then Tm.tt else .app (.prim .ae) (.lam .real .tt (Tm.mkImp within d))
          return (.guard (Tm.mkAnd (.app (.app (.prim .integrableOn) fn) set) ae)
            (.app (.app (.prim .integralOn) set) fn), .real)
        let a ← asReal (← term f sc pf lo)
        let c ← asReal (← term f sc pf hi)
        let b ← asReal (← term f ((v, .real) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body)
        let a1 := shift 1 0 a
        let c1 := shift 1 0 c
        -- (between the ends, in either order; numerals in order need no second case)
        let between := match a, c with
          | .num x, .num y => if x ≤ y then interval a1 c1 (.loc 0)
              else Tm.or (interval a1 c1 (.loc 0)) (interval c1 a1 (.loc 0))
          | _, _ => Tm.or (interval a1 c1 (.loc 0)) (interval c1 a1 (.loc 0))
        -- the integrand has to be defined at almost every number between the ends
        let d := Tm.defined b
        let fn := Tm.lam .real (Tm.mkAnd between d) b
        let ae := if d == .tt then Tm.tt else .app (.prim .ae) (.lam .real .tt (.imp between d))
        pure (.guard (Tm.mkAnd (.app (.app (.app (.prim .intervalIntegrable) fn) a) c) ae)
          (.app (.app (.app (.prim .intervalIntegral) a) c) fn), .real)
    | .chain (.tuple xs) [(.eq, .tuple ys)] => do
      -- `(a,b) = (c,d)`: componentwise
      if xs.length != ys.length then fail E.type
      let ps ← (xs.zip ys).mapM fun (a, b) => do relTm .eq (← term f sc pf a) (← term f sc pf b)
      pure (conjAll ps, .prop)
    -- `(a,b)\neq(0,0)`: pairs, not intervals
    | .chain (.tuple xs) [(.ne, .tuple ys)] => do
      if xs.length != ys.length then fail E.type
      let ps ← (xs.zip ys).mapM fun (a, b) => do relTm .eq (← term f sc pf a) (← term f sc pf b)
      pure (.not (conjAll ps), .prop)
    -- `(a,b)` as a set: the open interval (as after `\in`)
    | .tuple [a, b] => do
      -- (`(a,\infty)`, `(-\infty,b)` of an element of a type that the article binds with an
      -- order: the open ray)
      if isInfty true b != isInfty false a then
        let up := isInfty true b
        let st0 ← get
        let e ← tryCatch (some <$> term f sc none (if up then a else b)) (fun _ => do set st0; pure none)
        if let some (v, Ty.tvar k) := e then
          if let some r ← orderInterval (.tvar k) (if up then some v else none) (if up then none else some v) true true then
            return r
        set st0
      let sc' : Scope := (w!"@x", Ty.real) :: sc
      let p ← member f sc' (.loc 0, .real) (.tuple [a, b])
      pure (.lam .real .tt p, .fn .real .prop)
    | .finset xs => do
      -- `\{(0,0)\}`, `\{(a,b),(c,d)\}`: the pairs of numbers equal to one of the elements
      let pairs := xs.filterMap fun x => match x with | .tuple [a, b] => some (a, b) | _ => none
      if !xs.isEmpty && pairs.length == xs.length then
        let ts ← pairs.mapM fun (a, b) => do
          pure (← asReal (← term f sc none a), ← asReal (← term f sc none b))
        let eqs := ts.map fun (a, b) => Tm.and (.eq (.loc 1) (shift 2 0 a)) (.eq (.loc 0) (shift 2 0 b))
        match eqs with
        | e :: es =>
          return (.lam .real .tt (.lam .real .tt (es.foldl (fun acc q => .or acc q) e)), .fn .real (.fn .real .prop))
        | [] => fail E.unsupported
      -- `\{\xi,\kappa,D\}`: functions (of one type) equal to one of the elements
      let els ← xs.mapM fun x => term f sc none x
      match els with
      | (_, ty@(.fn _ _)) :: _ =>
        if els.all (·.2 == ty) then
          let eqs := els.map fun (t, _) => Tm.eq (.loc 0) (shift 1 0 t)
          match eqs with
          | e :: es => return (.lam ty .tt (es.foldl (fun acc q => .or acc q) e), .fn ty .prop)
          | [] => fail E.unsupported
      | _ => pure ()
      -- `\{g,h\}`, `\{1,g\}`: the elements of a type that the article binds equal to one of
      -- the elements (a numeral among them as an element of the type)
      -- (also of a type that the vocabulary builds from one, `F\setminus\{e\}` for an edge `e`)
      if let some (_, ty) := els.find? fun e => match e.2 with | .tvar _ => true | .tapp _ _ => e.2.bound | _ => false then
        let ts ← els.mapM fun (t, tt) => coerce t tt ty
        match ts.map fun t => Tm.eq (.loc 0) (shift 1 0 t) with
        | e :: es => return (.lam ty .tt (es.foldl (fun acc q => .or acc q) e), .fn ty .prop)
        | [] => fail E.unsupported
      -- `\{a,b\}`: the numbers equal to one of the elements
      let ts ← xs.mapM fun x => do asReal (← term f sc none x)
      let eqs := ts.map fun t => Tm.eq (.loc 0) (shift 1 0 t)
      match eqs with
      | e :: es => pure (.lam .real .tt (es.foldl (fun acc q => .or acc q) e), .fn .real .prop)
      | [] => fail E.unsupported
    -- connectives and quantifiers between formulas
    | .lnot x => do pure (.not (← propOf f sc pf x), .prop)
    -- (`a\wedge b`, `a\vee b` between two statements; between two elements of a lattice, the
    -- meet and the join: `a\vee b=c`, which the formula is then read as, `(a\vee b)=c`)
    | .land x y => do
      let st0 ← get
      tryCatch (do pure (.and (← propOf f sc pf x) (← propOf f sc pf y), .prop)) (latticeTerm (term f sc pf) (.land x y) st0)
    | .lor x y => do
      let st0 ← get
      tryCatch (do pure (.or (← propOf f sc pf x) (← propOf f sc pf y), .prop)) (latticeTerm (term f sc pf) (.lor x y) st0)
    | .limp x y => do pure (.imp (← propOf f sc pf x) (← propOf f sc pf y), .prop)
    | .liff x y => do pure (.iff (← propOf f sc pf x) (← propOf f sc pf y), .prop)
    -- `\forall I\in\mathbb{N}_0^n`: a multi-index, its components `I_1`, …, `I_n`
    | .quant isAll [v] (.sup base (.num n)) body =>
      if n < 2 || 8 < n then fail E.unsupported else
      let names := (List.range n).map fun k => v ++ [95] ++ (Nat.toDigits 10 (k + 1)).map Char.toNat
      term f sc pf (names.foldr (fun nm acc => MT.quant isAll [nm] base acc) body)
    -- `for all $(x,y)\in K$` inside a condition (`@tuplein K`): the components of a pair in a set
    -- of pairs, each of the kind of its place
    | .quant isAll vs (.app (.id [64, 116, 117, 112, 108, 101, 105, 110]) [d]) body => do
      if let some v := vs.find? fun v => (lookupLocal sc v).isSome then fail E.shadow v
      let (dt, dty) ← term f sc none d
      let n := vs.length
      let (tys, res) := (List.range n).foldl (fun (acc : List Ty × Ty) _ => match acc.2 with
        | .fn a b => (acc.1 ++ [a], b)
        | r => (acc.1, r)) (([] : List Ty), dty)
      if tys.length != n || res != .prop then fail E.type
      let sc' : Scope := (vs.zip tys).reverse ++ sc
      let b ← propOf f sc' (pf.map fun (s, t) => (shift n 0 s, t)) body
      let m := (List.range n).foldl (fun acc i => Tm.app acc (.loc (n - 1 - i))) (shift n 0 dt)
      let inner := if isAll then Tm.imp m b else Tm.and m b
      pure (tys.foldr (fun t acc => if isAll then Tm.all t acc else Tm.ex t acc) inner, .prop)
    | .quant isAll vs marked body =>
      -- each variable ranges over the real numbers in `dom`, or over the integers in it (`for
      -- all $n\ge1$` inside a condition, `aloneDom`)
      match vs with
      | [] => do pure (← propOf f sc pf body, .prop)
      | v :: rest => do
        if (lookupLocal sc v).isSome then fail E.shadow v
        let pf' := pf.map fun (s, t) => (shift 1 0 s, t)
        -- (a letter without a domain, `$x_i\ge0$ for all $i$`, `$f(x)\ge0$ for all $x$`: the values at which its terms exist)
        if let some (dflt, _) := Math.valueUses marked then
          noteUnsaid [v]
          let inner : MT := if rest.isEmpty then body else .quant isAll rest marked body
          match ← valueDomain sc vs v (MT.valueTerms v 64 body) (premises := if isAll then premisesOf 8 body else []) with
          | none => return ← term f sc pf (.quant isAll [v] dflt inner)
          | some d =>
            match ← d.close v with
            | .inl s => return ← term f sc pf (.quant isAll [v] s inner)
            | .inr (ty, p) =>
              let b ← propOf f ((v, ty) :: sc) pf' inner
              let m := (p.map fun p => Tm.app p (.loc 0)).getD .tt
              return (if isAll then .all ty (if m == .tt then b else .imp m b) else .ex ty (if m == .tt then b else .and m b), .prop)
        -- (`\exists N\ \forall n\ge N:\ …`: nothing says what `N` is, and nothing has to)
        let marked : MT := if !isAll && (Math.aloneOf marked).2 && Math.isUnstatedReals (Math.aloneOf marked).1 &&
            vs.all (fun w => Math.isIndexLetter w && onlyStarts w 64 body) then .id w!"\\mathbb{R}" else marked
        let st0 ← get
        if let some m := bindLoose (explained sc st0) isAll vs marked body then return ← term f sc pf m
        -- (`$\sum_{k=0}^na_k\ge0$ for all $n$`: an index of the sequence)
        if let some d ← indexDomain sc v marked (endTerms v 64 body) then
          if let .inl s ← d.close v then
            noteUnsaid [v]
            return ← term f sc pf (.quant isAll [v] s (if rest.isEmpty then body else .quant isAll rest marked body))
        let (dom, ints) ← aloneDom vs marked
        -- (`for all $x>0$ and $y>0$` behind a statement, `If $f(x)>0$ for all $x>0$, …` after `Let $x$ and $y$ be integers.`)
        let held ← if (Math.aloneOf marked).2 && (Math.sharedWith dom).isNone then heldSort v dom [body] else pure none
        let ints := held.getD ints
        -- (`$x_l\ge0$ for all $1\le l\le n$`, `$a_l\ge0$ for all sufficiently large $l$`: a letter at the index of a list is an integer, whatever its name is)
        let large : Bool := match marked with | .ival (.id (64 :: 78 :: _)) .. => true | _ => false
        let ints : Bool ← if ints || !(large || Math.boundAlone marked) || (← get).letters.contains v then pure ints else atIndex sc v [body]
        -- (in the second reading of a sentence, `for all $x$` is about the elements of a type of the article)
        if (Math.aloneOf marked).2 && (Math.sharedWith dom).isNone then
          if let some el ← elementType [v] then
            let sc' : Scope := (v, el) :: sc
            let m ← if Math.isBareDomain dom then pure Tm.tt else (·.1) <$> term f sc' none (boundsOf v dom)
            let b ← propOf f sc' pf' (.quant isAll rest marked body)
            return (if isAll then .all el (if m == .tt then b else .imp m b) else .ex el (if m == .tt then b else .and m b), .prop)
        -- (`for all $x\in\{0,1\}$` beside a ring)
        if isNumeralSet dom then
          if let some el ← openType [v] then
            let sc' : Scope := (v, el) :: sc
            let (m, _) ← term f sc' none (.chain (.id v) [(.mem, dom)])
            let b ← propOf f sc' pf' (.quant isAll rest dom body)
            return (if isAll then .all el (.imp m b) else .ex el (.and m b), .prop)
        -- (a set of elements of a vocabulary's type, `for all $g\in G$` of a group: the
        -- variable is one of them, not a number)
        -- (`for all $z\in\mathbb{C}$`: the type that the vocabulary's symbol names, every object
        -- of it)
        let symTy : Option Ty ← match dom with
          | .id n => do
            if (lookupLocal sc n).isSome then pure none else
            pure (((← get).vocab.symbols.find? fun sy => sy.sym == n && sy.const.isNone && isBase sy.ty).map (·.ty))
          -- (the points of an interval that is a type, `Doc.onOwnDomain`)
          | .app (.id s) [.num k] => do
            let st ← get
            pure (if s == w!"@points" then (st.vocab.intervals[k]?).map (·.ty) else none)
          | _ => pure none
        if let some t := symTy then
          let b ← propOf f ((v, t) :: sc) pf' (.quant isAll rest dom body)
          return (if isAll then .all t b else .ex t b, .prop)
        -- (a type that the article binds, `for all $a\in K$ and $v\in V$`: every element of it)
        if let .id n := dom then
          if let some (_, .kind k) := lookupLocal sc n then
            let b ← propOf f ((v, .tvar k) :: sc) pf' (.quant isAll rest dom body)
            return (if isAll then .all (.tvar k) b else .ex (.tvar k) b, .prop)
        let elTy : Option Ty ← match dom with
          | .id n => match lookupLocal sc n with
            | some (_, .fn a .prop) => pure (if isBase a || a.bound then some a else none)
            | _ => pure none
          | _ => pure none
        -- (a set of elements of a type that the article binds, `\exists e\in E(P)`, `\forall v\in N(u)`, or of a type of the vocabulary, `\forall
        -- y\in\mathbb{R}^n`)
        let elTy : Option Ty ← match elTy with
          | some a => pure (some a)
          | none => do
            let st0 ← get
            let rec numbers : MT → Bool
              | .id _ | .interval .. | .ival .. | .tuple _ | .finset _ => true
              | .setOf _ d _ => numbers d
              | _ => false
            let objects : Bool := !st0.vocab.types.isEmpty && !numbers dom
            if (st0.tyVars.isEmpty && !objects) || (Math.aloneOf marked).2 then pure none else
            tryCatch (do
                match (← term f sc none dom).2 with
                | .fn a .prop => if a.bound || (objects && isBase a && (← ownTy a)) then pure (some a) else do set st0; pure none
                | _ => do set st0; pure none) fun _ => do set st0; pure none
        if let some a := elTy then
          let (d, _) ← term f sc none dom
          let m := Tm.app (shift 1 0 d) (.loc 0)
          let b ← propOf f ((v, a) :: sc) pf' (.quant isAll rest dom body)
          return (if isAll then .all a (.imp m b) else .ex a (.and m b), .prop)
        let sc' : Scope := (v, Ty.real) :: sc
        let m ← member f sc' (.loc 0, .real) dom
        -- (a letter the article declares to be an integer)
        let declared := declaredInt (← get) v (.loc 0)
        -- (a bound on one side, `for all $i\ge2$`, `for all $x>0$`: the values with it at which the terms of the letter exist;
        -- of the index of an infinite sequence: the natural numbers)
        let bound : List MT := [boundsOf v dom]
        let (isNat, more) : Bool × List Tm ← if !Math.boundAlone marked || boundedBoth vs v bound then pure (false, []) else do
          match ← valueDomain sc vs v (MT.valueTerms v 64 body) (bound := true) (given := bound)
              (carry := (vs.dropWhile (· != v)).drop 1 ++ rangedLetters v 64 isAll body) (premises := if isAll then premisesOf 8 body else []) with
          | none => pure (false, [])
          | some d =>
            let isNat : Bool := match d.base with | .set (.id s) => s == w!"\\mathbb{N}" && ints | _ => false
            let elsewhere : Bool := match d.base with | .type ty _ => ty != Ty.real | _ => false
            if elsewhere then pure (false, []) else
            let (cs, p) := d.beyond v bound
            let ps ← (cs.filter fun (c : MT) => match c with | .chain (.id w) [(.mem, .id s)] => !(w == v && isNat && s == w!"\\mathbb{N}") | _ => true).mapM
              (propOf f sc' none)
            pure (isNat, ps ++ (p.map (newConditions m)).getD [])
        let m := match (if ints then Tm.app (.prim (if isNat then .isNat else .isInt)) (.loc 0) else declared), m with
          | .tt, m => m
          | i, .tt => i
          | i, m => .and i m
        let m := more.foldl Tm.mkAnd m
        let b ← propOf f sc' pf' (.quant isAll rest marked body)
        -- (over all real numbers, without a condition)
        pure (if isAll then .all .real (if m == .tt then b else .imp m b)
          else .ex .real (if m == .tt then b else .and m b), .prop)
    -- `x\notin A`
    | .chain x [(.nmem, dom)] => do
      -- (`(a,b)\notin S`: a pair that is not in a set of pairs)
      if let .tuple xs := x then
        if xs.length ≥ 2 then
          let st0 ← get
          if let some (p, _) ← tryCatch (some <$> term f sc pf (.chain x [(.mem, dom)])) (fun _ => do set st0; pure none) then
            return (.not p, .prop)
      if isNumeralSet dom then
        if let some r ← typedNumerals (term f sc pf) sc x [(.nmem, dom)] then return r
        setNumerals sc x [(.nmem, dom)]
        if let some φ ← amongNumerals (term f sc pf) x dom then return (.not (← propOf f sc pf φ), .prop)
      let a ← term f sc pf x
      pure (.not (← member f sc a dom), .prop)
    -- `A\subseteq B`: every real number in `A` is in `B`
    -- `\supp u(\cdot,t)\cup\supp p(\cdot,t)\subseteq K`: the supports, in `K`
    | .chain x [(.subset, k)] => do
      if isNumeralSet x && isNumeralSet k then
        if let some r ← typedNumerals (term f sc pf) sc x [(.subset, k)] then return r
        setNumerals sc x [(.subset, k)]
      let st ← get
      let rec supps : Nat → MT → Option (List (Codes × List MT))
        | 0, _ => none
        | g + 1, m => match m with
          | .mul (.id s) (.app (.id u) args) =>
            if s == w!"supp" && (st.fields.lookup u).isSome then some [(u, args)] else none
          | .mul (.id s) (.id u) =>
            if s == w!"supp" && (st.fields.lookup u).isSome then some [(u, [])] else none
          | .app (.id c) [a, b] =>
            if c == w!"\\cup" then do some ((← supps g a) ++ (← supps g b)) else none
          | _ => none
      -- sets of points of `ℝⁿ`: `K\subseteq L`
      let sets ← tryCatch (do
          let (a, aty) ← term f sc pf x
          let (b, bty) ← term f sc pf k
          -- (a set of pairs of numbers beside a set of pairs of points: the points in it)
          let (a, aty, b, bty) ← (do
            if aty == bty then return (a, aty, b, bty)
            match ← tryCatch (some <$> coerce b bty aty) fun _ => pure none with
            | some b' => pure (a, aty, b', aty)
            | none =>
              match ← tryCatch (some <$> coerce a aty bty) fun _ => pure none with
              | some a' => pure (a', bty, b, bty)
              | none => pure (a, aty, b, bty) : M (Tm × Ty × Tm × Ty))
          match predArgs aty with
          -- (and sets of elements of a vocabulary's type, `A\subseteq X` in a space: over its
          -- elements, not over numbers)
          | some tys => pure (if aty == bty && (2 ≤ tys.length || tys.any (· != .real)) then some (setSubN tys a b) else none)
          | none => pure none) fun _ => pure none
      match sets with
      | some p => pure (p, .prop)
      | none =>
      match supps 8 x with
      | none => do
        -- (`Let $U$ be an open set.` beside a space `X`: a set of real numbers, which is no part of a set of points of `X`)
        let st0 ← get
        let setOfElements (m : MT) : M Bool := tryCatch (do
          let (_, t) ← term f sc pf m
          pure (match t with | .fn t .prop => t != .real && ofElements st.vocab t | _ => false)) fun _ => pure false
        let ofNumbers (m : MT) : Option Codes := match m with
          | .id n => if (lookupLocal sc n).any (·.2 == .fn .real .prop) then some n else none
          | _ => none
        let mixed : Option (Codes × MT) ← (do
          if let some n := ofNumbers x then if ← setOfElements k then return some (n, k)
          if let some n := ofNumbers k then if ← setOfElements x then return some (n, x)
          pure none : M (Option (Codes × MT)))
        set st0
        if let some (n, m) := mixed then
          let name (d : Codes) (x : Codes) : Codes := if x.isEmpty || x.contains 64 then d else [36] ++ x ++ [36]
          let u : Codes := if n.isEmpty || n.contains 64 then w!"U" else n
          fail E.stop (name w!"the object" n ++ w!" is a set of real numbers here, and " ++ name w!"the other set" ((shortText 16 m).getD []) ++
            w!" is a set of elements of a structure: say of which structure it is a subset (`subset $" ++ u ++ w!"$ of $X$` for `set $" ++ u ++ w!"$`)")
        let sc' : Scope := (w!"@x", Ty.real) :: sc
        let a ← member f sc' (.loc 0, .real) x
        let b ← member f sc' (.loc 0, .real) k
        pure (.all .real (.imp a b), .prop)
      | some ss => do
        let (kt, kty) ← term f sc pf k
        let ps ← ss.mapM fun (u, args) => do
          let some i := st.fields.lookup u | fail E.type
          let (F, _, _) ← head f sc (.id u)
          let comps := if 1 < i.dim then (List.range i.dim).map fun c => Tm.app F (.num (c + 1)) else [F]
          -- the slice in the spatial coordinates (`u(\cdot,t)`), or the field
          let rest ← (args.filter fun a => match a with | .id c => c != w!"\\cdot" | _ => true).mapM fun a => do
            asReal (← term f sc pf a)
          let s := if args.isEmpty then i.coords else i.space
          if kty != Ty.setN s then fail E.type
          pure (comps.map fun c =>
            let slice := (List.range s).foldl (fun acc _ => Tm.lam .real .tt acc)
              (applyN (shift s 0 c) (((List.range s).map fun j => Tm.loc (s - 1 - j)) ++ rest.map (shift s 0)))
            -- on a torus, in `K` up to integer translations
            Tm.app (.app (.prim (.supportIn s)) slice) (if i.periodic then latticeSet s kt else kt))
        pure (conjAll ps.flatten, .prop)
    | .chain x [(.supset, y)] => do
      -- (sets of elements of a vocabulary's type: over its elements)
      let st0 ← get
      let elems ← tryCatch (do
          let (a, aty) ← term f sc pf x
          let (b, bty) ← term f sc pf y
          match predArgs aty with
          | some tys => pure (if aty == bty && tys.any (· != .real) then some (setSubN tys b a) else none)
          | none => pure none) fun _ => pure none
      if let some p := elems then return (p, .prop)
      set st0
      let sc' : Scope := (w!"@x", Ty.real) :: sc
      let a ← member f sc' (.loc 0, .real) x
      let b ← member f sc' (.loc 0, .real) y
      pure (.all .real (.imp b a), .prop)
    -- `\sup_{t\in D} e<\infty`: bounded above on `D`
    | .chain (.bound true (.image body v dom)) [(.lt, inf)] =>
      if !isInfty true inf then chainRest f sc pf (.bound true (.image body v dom)) [(.lt, inf)] else do
      -- (over several letters, `\sup_{x,y\in A} e<\infty`)
      let (vs, e) := lettersUnder false 32 (.image body v dom)
      if vs.length > 1 then
        notAgain sc w!"supremum" w!"\\sup" vs
        let vs ← wholeUnder sc w!"supremum" vs e
        let (ds, a) ← atLetters f ((w!"@M", .real) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) e vs
        return (.ex .real (ds.foldr (fun d p => .all .real (.imp d p)) (definedAnd a (.le a (.loc ds.length)))), .prop)
      if let .setOf (.id _) _ conds := dom then notStray sc w!"under the supremum" [v] conds [body]
      let dom := match ← wholeUnder sc w!"supremum" vs e with
        | [(_, d)] => d
        | _ => dom
      let sc' : Scope := (v, .real) :: (w!"@M", .real) :: sc
      let pf' := pf.map fun (s, t) => (shift 2 0 s, t)
      let d ← member f sc' (.loc 0, .real) dom
      let e ← asReal (← term f sc' pf' body)
      -- each value is defined (a norm finite) and at most `M`
      pure (.ex .real (.all .real (.imp d (definedAnd e (.le e (.loc 1))))), .prop)
    -- `\limsup_{t\uparrow a} e=\infty`: unbounded as `t` tends to `a` (from below, above,
    -- or both), within the domain of the fields of `e`
    | .chain (.app (.id op) [.id v, a, body]) [(.eq, inf)] =>
      if !isInfty true inf || !(op == w!"@limsup-" || op == w!"@limsup+" || op == w!"@limsup") then
        chainRest f sc pf (.app (.id op) [.id v, a, body]) [(.eq, inf)] else do
      let st ← get
      -- `∀ M, ∀ δ > 0, ∃ v, 0 < |v - a| < δ (on the chosen side), v in the domain, e(v) > M`
      let sc' : Scope := (v, .real) :: (w!"@d", .real) :: (w!"@M", .real) :: sc
      let pf' := pf.map fun (s, t) => (shift 3 0 s, t)
      let a' ← asReal (← term f sc' pf' a)
      let e ← asReal (← term f sc' pf' body)
      let near := if op == w!"@limsup-" then Tm.and (.lt (.sub a' (.loc 1)) (.loc 0)) (.lt (.loc 0) a')
        else if op == w!"@limsup+" then Tm.and (.lt a' (.loc 0)) (.lt (.loc 0) (.add a' (.loc 1)))
        else Tm.and (.lt (.num 0) (.abs (.sub (.loc 0) a'))) (.lt (.abs (.sub (.loc 0) a')) (.loc 1))
      -- the time domain of a field of `e`, and the domain of a function of the text
      let tdom : Option Tm := (st.fields.findSome? fun (n, i) =>
        if i.time && (mtIds 64 body).contains n then i.doms.getLast? else none).bind id
      let inDom := conjAll ((tdom.toList.map fun d => Tm.app d (.loc 0)) ++ (← nearDomain f sc' v a' body))
      pure (.all .real (.all .real (.imp (.lt (.num 0) (.loc 0))
        (.ex .real (conjAll [near, inDom, definedAnd e (.lt (.loc 2) e)])))), .prop)
    -- `\lim_{v\to a} e=\infty` (`-\infty`): beyond every bound near `a` (beyond every bound of
    -- `v` for `a=\infty`), within the points where `e` is defined (for an index, the natural
    -- numbers), which accumulate at `a`
    | .chain (.limit v target body) [(.eq, inf)] =>
      if !(isInfty true inf || isInfty false inf) then do
        -- (`\lim_{n\to\infty}a_n=a` with no number `a`, as for `a_n\to a`)
        if ← limitOfOwnLetter sc inf then
          if let .id ln := inf then fail E.undefined ln
        -- (`\lim_{n\to\infty}x_n=a`, `x_n\to a` as `n\to\infty`, of a sequence of elements of a
        -- type that the article binds: `x_n\to a`, the convergence of the vocabulary)
        if isInfty true target && (lookupLocal sc v).isNone then
          let st0 ← get
          let typed ← tryCatch (do
              let (_, bty) ← term f ((v, .real) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) body
              pure (match bty with | .tvar _ => true | _ => false)) fun _ => pure false
          set st0
          if typed then return ← term f sc pf (.app (.id w!"@tendsto") [.limit v target body, inf])
        chainRest f sc pf (.limit v target body) [(.eq, inf)]
      else do
      if (lookupLocal sc v).isSome then fail E.shadow v
      let up := isInfty true inf
      let toInf := isInfty true target
      -- (`v` is `loc 0`, the nearness `d` (or the bound `N`) `loc 1`, `M` `loc 2`)
      let sc' : Scope := (v, .real) :: (w!"@d", .real) :: (w!"@M", .real) :: sc
      let pf' := pf.map fun (s, t) => (shift 3 0 s, t)
      let e ← asReal (← term f sc' pf' body)
      let a' ← if toInf then pure (Tm.num 0) else asReal (← term f sc' pf' target)
      let own ← if toInf then pure [] else nearDomain f sc' v a' body
      let inDom := if isIndex (← get) v && toInf then Tm.and (.app (.prim .isNat) (.loc 0)) (Tm.defined e)
        else if own.isEmpty then Tm.defined e else conjAll (own ++ (if Tm.defined e == .tt then [] else [Tm.defined e]))
      let near := if toInf then Tm.le (.loc 1) (.loc 0)
        else Tm.and (.lt (.num 0) (.abs (.sub (.loc 0) a'))) (.lt (.abs (.sub (.loc 0) a')) (.loc 1))
      let big := if up then Tm.lt (.loc 2) e else Tm.lt e (.loc 2)
      -- (`d > 0` for a finite `a`; in the scope `d :: M :: sc`)
      let pos := if toInf then Tm.tt else Tm.lt (.num 0) (.loc 0)
      -- (the accumulation does not mention `M`: `subst` drops its binder)
      let accumulate := Tm.all .real (.imp (Tm.subst (.num 0) 1 pos)
        (.ex .real (Tm.subst (.num 0) 2 (.and inDom near))))
      let diverge := Tm.all .real (.ex .real (.and pos (.all .real (.imp (.and inDom near) big))))
      pure (.and accumulate diverge, .prop)
    -- `a\equiv b\pmod m`: `m` divides `a-b`
    | .chain x [(.equiv, .app (.id md) [y, m])] =>
      if md == w!"@mod" then do
        -- (a congruence is between integers)
        let a ← asReal (← term f sc pf x)
        let b ← asReal (← term f sc pf y)
        if m matches .num 1 then
          fail E.stop w!"a congruence modulo $1$ is about real numbers, and congruences are read of integers: write that the difference is an integer ($x-y\\in\\mathbb{Z}$)"
        integerArgs [.w w!"modulo"] [m]
        let (d, _) ← term f sc pf (.chain m [(.dvd, .minus x y)])
        pure (.and (.app (.prim .isInt) a) (.and (.app (.prim .isInt) b) d), .prop)
      else chainRest f sc pf x [(.equiv, .app (.id md) [y, m])]
    | .chain x rest => do
      -- `a\equiv b\equiv c\pmod m`, `a=b\equiv c\pmod m`: a statement for each link
      if let some φs := modularLinks x rest then
        return (conjAll (← φs.mapM fun φ => do pure (← term f sc pf φ).1), .prop)
      if rest.any fun l => (withModulus l.2).isSome then
        fail E.stop w!"a modulus belongs to a congruence: write `\\equiv` in front of it ($a\\equiv b\\pmod m$)"
      if let some r ← typedNumerals (term f sc pf) sc x rest then return r
      setNumerals sc x rest
      numbersInRing sc x rest
      if let [(.mem, dom)] := rest then
        if let some φ ← amongNumerals (term f sc pf) x dom then return (← propOf f sc pf φ, .prop)
      -- an equation between fields (`\partial_tu+\nabla p=f`, `\nabla\cdot u=0`,
      -- `u(\cdot,0)=0`): componentwise, at every point of the fields' domain
      let st ← get
      match rest with
      | [(.eq, y)] =>
        if !(fieldsIn st.fields 16 x ++ fieldsIn st.fields 16 y).isEmpty
            || appliesVector st.fields 16 x || appliesVector st.fields 16 y
            || (match x with | .app (.id n) _ => (st.fields.lookup n).isSome | _ => false) then
          fieldEq f sc x y
        else chainRest f sc pf x rest
      -- `f''\ge0`, `f\le g`, `0\le f\le1` of real functions: at every point where these are defined, by their signatures and
      -- definitions (of the line, without one)
      | _ =>
        let order (r : Rel) : Bool := r == .le || r == .lt || r == .ge || r == .gt
        if !(rest.all (order ·.1)) then chainRest f sc pf x rest else
        let st0 ← get
        let isF (t : Ty) : Bool := t == .fn .real .real
        -- (of several relations, only where one side is a letter for a function: each side is read twice otherwise)
        let named : Bool ← if rest.length == 1 then pure true else (x :: rest.map (·.2)).anyM fun m => do
          let n? : Option Codes := match m with
            | .id n | .sup (.id n) _ => some n
            | _ => none
          match n? with
          | none => pure false
          | some n => match lookupLocal sc n with
            | some (_, t) => pure (isF t)
            | none => pure ((← lookupGlob n).any fun (_, g) => isF g.ty)
        if !named then chainRest f sc pf x rest else
        let sides ← tryCatch (some <$> (x :: rest.map (·.2)).mapM (term f sc pf)) fun _ => pure none
        match sides with
        | some ts =>
          if ts.any (isF ·.2) && ts.all fun t => isF t.2 || t.2 == .real then do
            let ds ← fnDomains (member f) ((w!"@t", .real) :: sc) .real 4096 (x :: rest.map (·.2)) []
            let inDom := conjAll ((ds.filter (· != .tt)).eraseDups)
            let body ← fnChain ts (rest.map (·.1))
            pure (.all .real (if inDom == .tt then body else .imp inDom body), .prop)
          else do set st0; chainRest f sc pf x rest
        | none => do set st0; chainRest f sc pf x rest
    | .conj xs => do
      let ps ← xs.mapM fun x => do
        let (p, t) ← term f sc pf x
        if t == .prop then pure p else fail E.type
      pure (conjAll ps, .prop)
    | .setOf pat dom conds => do
      notStray sc w!"in this set" (mtIds 32 pat) conds []
      -- (`\{l\ge1 : a_l>0\}`: a set of integers, as `\{k\ge1 : a_k>0\}`)
      let index : Bool ← match pat with
        | .id v => if !Math.isUnstatedReals dom || Math.isIndexLetter v || (← get).letters.contains v then pure false else atIndex sc v conds
        | _ => pure false
      setOf f sc pat (if index then .id w!"\\mathbb{Z}" else dom) conds
    | .setCond pat conds => do
      -- the variables that the set binds (`patLetters`) range over the reals where nothing says more
      let st ← get
      let conds := expandMem conds
      let (own, left) := patLetters pat conds
      -- (a family `e_b` does not prevent `e` from naming a variable)
      let defined (v : Codes) : Bool := st.globs.zipIdx.any fun (g, i) => g.key == v && visibleIn st i &&
        (!g.family || !standsAlone v 32 pat)
      -- (a letter of the text, `\{x+y : x\in A,\ y\in B\}` after `Let $x$ be …`: the set would bind it again)
      for v in own do
        if (lookupLocal sc v).isSome || defined v then fail E.shadow v
      -- (a function or an operation of the vocabulary is no variable, unless a condition says something of the letter alone, `0\le d\le1`)
      let isMap (v : Codes) : Bool := (v.head? == some 92 &&
          (Math.wFunctions.contains (v.drop 1) || Math.opSyms.contains (v.drop 1) ||
            [w!"cup", w!"cap", w!"times", w!"setminus", w!"circ", w!"complement", w!"dots", w!"ldots"].contains (v.drop 1))) ||
        !conds.any (standsAsValue v 32) && (st.vocab.methods.any (·.op == .fn v) ||
          st.vocab.symbols.any fun s => s.sym == v && (match s.ty with | .fn .. => true | _ => false))
      let left := left.filter fun v => (lookupLocal sc v).isNone && !defined v && !isMap v
      for v in left do
        -- (the text has bound the letter, and what is read here does not have it)
        if st.envBinders.any (·.name == v) || st.textLetters.contains v then
          fail E.finding (w!"$" ++ v ++ w!"$ is a letter of the text, and this set would bind it again: name what the set ranges over ($x\\in A$), or give its letters other names")
        -- (`\{(e,x^2) : -x\le e\le x\}`: a component of the elements that a condition puts between two bounds is a variable, and not Euler's number. Where the
        -- set also writes a power of `e`, it could be either)
        let ranges : Bool := v == [101] && (match pat with | .tuple xs => xs.any fun x => (match x with | .id w => w == v | _ => false) | _ => false) &&
          conds.any (betweenBounds v) && !(pat :: conds).any (hasPowerOf v 32)
        if !ranges && (v == [101] || (builtinConst v).isSome || st.vocab.symbols.any (·.sym == v)) then
          fail E.finding (w!"$" ++ v ++ w!"$ is a constant, and this set could also range over it: write $" ++ v ++ w!"\\in\\mathbb{R}$ among its conditions if it does, and name the set without $" ++
            v ++ w!"$ in its conditions if it does not")
      let vs := (openNames 32 [] pat).eraseDups
      let fresh := vs.filter fun v => own.contains v || left.contains v
      if fresh.isEmpty && !vs.isEmpty then
        fail E.finding w!"the text has bound every letter of the elements of this set: say what the set ranges over ($\\{f(x) : x\\in A\\}$)"
      notStray sc w!"in this set" fresh conds [pat]
      -- (an index without a set is an integer, as in `\{1\le k\le n : φ\}`; one that is compared with another letter of the element,
      -- a real number, is a real number too, `\{(m,r) : |m|\le r\le1\}`)
      let members := conds.flatMap memberLetters
      -- (an index of a list of the text is an integer, whatever its name is, and so are the letters between the same bounds, as below a maximum, `wholeLetters`:
      -- `\{|x_p-x_q| : 1\le p<q\le n\}`)
      let listed (v : Codes) : Bool := (pat :: conds).any (atList st v 32)
      let between : List Codes := match Math.orderedLetters conds with
        | some (_, ls, _, _) => ls.map (·.2)
        | none => []
      let between : List Codes := if between.any listed || (between.any (isIndex st) && between.all fun v => isIndex st v || v == [108]) then between else []
      let integers := fresh.filter fun v => !members.contains v &&
        (listed v || between.contains v || (isIndex st v && !besideReal st fresh conds v && !st.realLetters.contains v))
      -- a variable with a membership `v\in D` among the conditions (`D` a class)
      -- ranges over the elements of `D`; the others over the real numbers
      let classOf (v : Codes) : Option Codes := conds.findSome? fun c => match c with
        | .chain (.id v') [(.mem, .id d)] => if v' == v then some d else none
        | _ => none
      -- (the type of the elements of a set `D` of the sentence, of the result or of the article)
      let elems (d : MT) : M (Option Ty) := do
        let st1 ← get
        tryCatch (do
            let t ← match d with
              | .id n => match lookupLocal sc n with
                | some (_, .kind k) => pure (Ty.fn (.tvar k) .prop)
                | some (_, t) => pure t
                | none => pure (← term f sc none d).2
              | _ => pure (← term f sc none d).2
            match t with
            | .fn a .prop => pure (some a)
            | _ => do set st1; pure none) fun _ => do set st1; pure none
      -- (`\{x,y\}\in E` for a set `E` of unordered pairs: `x` and `y` are of the type of their members)
      let pairs : List (Codes × Codes × MT) := conds.filterMap fun c => match c with
        | .chain (.finset [.id a, .id b]) [(.mem, d)] => some (a, b, d)
        | _ => none
      let pairTy ← pairs.mapM fun (a, b, d) => do
        match ← elems d with
        | some (.tapp (.tcon k) t) => pure (some (a, b, k, t))
        | _ => pure none
      let pairTy := pairTy.filterMap id
      let ftys ← fresh.mapM fun v => do
        match classOf v with
        | some d => match lookupLocal sc d, ← lookupGlob d with
          | none, some (_, g) => match g.ty with
            | .fn a .prop => pure a
            | _ => pure Ty.real
          | some _, _ => pure ((← elems (.id d)).getD Ty.real)
          | none, none => pure (match ← elems (.id d) with | some a => if a.bound then a else .real | none => .real)
        | none => match pairTy.find? fun (a, b, _, _) => a == v || b == v with
          | some (_, _, _, t) => pure t
          | none =>
            -- (`v\in N(u)`, `v\in V\setminus W`: a set of elements of a type that the article binds)
            let from_ := conds.findSome? fun c => match c with
              | .chain (.id v') [(.mem, d)] => if v' == v then some d else none
              | _ => none
            match from_ with
            | some d => pure (match ← elems d with | some a => if a.bound then a else .real | none => .real)
            -- (nothing says what the set ranges over: real numbers, or the elements of a type of the article)
            | none => do
              let el ← elementType [v]
              pure (el.getD Ty.real)
      let fv := fresh.zip ftys
      let sc' := fv.reverse ++ sc
      let cs ← conds.mapM fun c => do
        let (p, t) ← term f sc' none c
        if t == .prop then pure p else fail E.type
      let ints : List Tm := integers.filterMap fun v => match lookupLocal sc' v with
        | some (i, .real) => some (.app (.prim .isInt) (.loc i))
        | _ => none
      let body := conjAll (ints ++ cs)
      let lams (b : Tm) : Tm := fv.foldr (fun (_, t) acc => Tm.lam t .tt acc) b
      let tyOf : Ty := ftys.foldr Ty.fn .prop
      -- the image `{(e₁,e₂) : conds}` as the relation `(p,q) ↦ ∃ vars, conds ∧ p = e₁ ∧ q = e₂`
      let image2 (e1 e2 : MT) : M (Tm × Ty) := do
        let k := fresh.length
        let a ← term f sc' none e1
        let b ← term f sc' none e2
        let aty := if (← intervalOf a.2).isSome then a.2 else Ty.real
        let bty := if (← intervalOf b.2).isSome then b.2 else Ty.real
        let a' ← coerce a.1 a.2 aty
        let b' ← coerce b.1 b.2 bty
        -- under the existentials, `p` and `q` are `loc (k+1)` and `loc k`
        let inner := Tm.and (shift 2 k body)
          (.and (.eq (.loc (k + 1)) (shift 2 k a')) (.eq (.loc k) (shift 2 k b')))
        let exs := fv.foldr (fun (_, t) acc => Tm.ex t acc) inner
        pure (.lam aty .tt (.lam bty .tt exs), .fn aty (.fn bty .prop))
      match pat with
      | .id v => if fresh == [v] then pure (lams body, tyOf) else fail E.unsupported
      | .tuple [e1, e2] =>
        match e1, e2 with
        -- `{(u,v) : conds}`: a pattern of two variables (`{(x,x) : …}` is an image)
        | .id v1, .id v2 =>
          if v1 != v2 && fresh == [v1, v2] then pure (lams body, tyOf) else image2 e1 e2
        | _, _ => image2 e1 e2
      | e => do
        -- the image `{e : conds}` as the set `y ↦ ∃ vars, conds ∧ y = e`
        let k := fresh.length
        if k == 0 then fail E.unsupported
        let a ← term f sc' none e
        -- (`\{\{\pi(x),\pi(y)\} : \{x,y\}\in E\}`: pairs from pairs)
        let a ← match pairTy, a.2 with
          | (_, _, c, _) :: _, .fn t .prop => match ← asPair a.1 a.2 (.tapp (.tcon c) t) with
            | some p => pure (p, Ty.tapp (.tcon c) t)
            | none => pure a
          | _, _ => pure a
        let (a', aty) ← if (← intervalOf a.2).isSome then pure a else valueOf a
        let inner := Tm.and (shift 1 k body) (.eq (.loc k) (shift 1 k a'))
        let exs := fv.foldr (fun (_, t) acc => Tm.ex t acc) inner
        pure (.lam aty .tt exs, .fn aty .prop)
    | .equiv x y => do
      let (p, pt) ← term f sc pf x
      let (q, qt) ← term f sc pf y
      if pt != .prop || qt != .prop then fail E.type
      pure (.and p (.iff p q), .prop)
    | .image (.tuple [e1, e2]) v (.id dom) => do
      -- {(e1(v), e2(v)) : v ∈ D} as the relation (r, n) ↦ ∃ v ∈ D, e1 = r ∧ e2 = n
      let some (dp, dg) ← (if (lookupLocal sc dom).isSome then pure none else lookupGlob dom) | pairsOver (fun sc m => term f sc none m) (member f) sc e1 e2 v (.id dom)
      let vty ← match dg.ty with | .fn a .prop => pure a | _ => fail E.type
      let sc' := (v, vty) :: (w!"", .real) :: (w!"", .real) :: sc
      let a ← asReal (← term f sc' none e1)
      let b ← asReal (← term f sc' none e2)
      let body := Tm.and (.app (.glob dp) (.loc 0)) (.and (.eq a (.loc 2)) (.eq b (.loc 1)))
      pure (.lam .real .tt (.lam .real .tt (.ex vty body)), .fn .real (.fn .real .prop))
    | .image (.tuple [e1, e2]) v dom => pairsOver (fun sc m => term f sc none m) (member f) sc e1 e2 v dom
    | .image e v (.id dom) => do
      -- {e(v) : v ∈ D} as the set y ↦ ∃ v ∈ D, e = y (`D` a set of the sentence, or of the
      -- article)
      -- (a set that a map of the result is on, `\max_{p\in H}|u(p)|` for `u\colon H\to
      -- \mathbb{R}`: the elements of its domain, as `Let $p\in H$.` binds one)
      let name : Codes := 92 :: (w!"@S" ++ dom)
      let envB : List BindInfo := (← get).envBinders
      let onDomain : Option Nat := (sc.findSome? fun ((n, t) : Local) => match t with
          | .kind j => if n == name then some j else none
          | _ => none).orElse fun _ => envB.findSome? fun (b : BindInfo) => match b.ty with
          | .kind j => if b.name == name then some j else none
          | _ => none
      let (d, vty) ← match onDomain with
        | some j => pure (Tm.lam (.tvar j) .tt .tt, Ty.tvar j)
        | none =>
        match lookupLocal sc dom with
        | some (i, .fn a .prop) => pure (Tm.loc (i + 2), a)
        -- (a type that the article binds: all its elements)
        | some (_, .kind k) => pure (Tm.lam (.tvar k) .tt .tt, Ty.tvar k)
        | some _ => fail E.type
        | none => do
          match ← lookupGlob dom with
          | some (dp, dg) =>
            match dg.ty with
            | .fn a .prop => pure (Tm.glob dp, a)
            | _ => fail E.type
          | none =>
            -- (a type of the vocabulary, or a set that it names: the set that the symbol is)
            let (s, sty) ← term f sc none (.id dom)
            match sty with
            | .fn a .prop => pure (shift 2 0 s, a)
            | _ => fail E.type
      if (lookupLocal sc v).isSome then fail E.shadow v
      let sc' := (v, vty) :: (w!"", .real) :: sc
      let (a, aty) ← valueOf (← term f sc' none e)
      pure (.lam aty .tt (.ex vty (.and (.app d (.loc 0)) (.eq a (.loc 1)))), .fn aty .prop)
    | .image e v dom => do
      -- {e(v) : v ∈ D} for a set D of elements of a type (`\max_{R\in\mathcal{G}\setminus B}
      -- g(R)`): y ↦ ∃ v ∈ D, e = y
      let st0 ← get
      let typed : Option (Tm × Ty) ← tryCatch (do
          let (s, sty) ← term f sc none dom
          match sty with
          | .fn et .prop => pure (if et == .real then none else some (s, et))
          | _ => pure none) fun _ => do
        set st0
        pure none
      if let some (s, et) := typed then
        if (lookupLocal sc v).isSome then fail E.shadow v
        let sc' := (v, et) :: (w!"", .real) :: sc
        let (a, aty) ← valueOf (← term f sc' none e)
        return (.lam aty .tt (.ex et (.and (.app (shift 2 0 s) (.loc 0)) (.eq a (.loc 1)))), .fn aty .prop)
      -- {e(v) : v ∈ D} for a set D of real numbers: y ↦ ∃ v ∈ D, e = y
      let sc' := (v, Ty.real) :: (w!"", .real) :: sc
      let m ← member f sc' (.loc 0, .real) dom
      let m := match declaredInt (← get) v (.loc 0) with
        | .tt => m
        | i => .and i m
      let (a, aty) ← valueOf (← term f sc' none e)
      pure (.lam aty .tt (.ex .real (.and m (.eq a (.loc 1)))), .fn aty .prop)
    | .cases rows => casesRows f sc pf rows
    | .interval lo hi => do
      -- `[x,y]` of two elements of a type that has a bracket (a Lie algebra): their bracket
      let st0 ← get
      let both ← tryCatch (some <$> do
          let a ← term f sc none lo
          let b ← term f sc none hi
          pure (a, b)) fun _ => pure none
      if let some (a, b) := both then
        if a.2 == b.2 && a.2 != .real && (← method a.2 (.fn w!"@bracket")).isSome &&
            (((← method a.2 (.fn w!"@bracket")).map (·.2)) == some (.fn a.2 (.fn a.2 a.2))) then
          return ← callMethod a.2 (.fn w!"@bracket") [a.1, b.1]
        -- (of two elements of a type that the article binds without a bracket)
        if let .tvar _ := a.2 then
          if a.2 == b.2 then
            -- (of a type bound with an order: the interval between the two)
            if let some r ← orderInterval a.2 (some a.1) (some b.1) false false then return r
            fail E.finding (w!"the bracket of two elements of " ++ (← tyName a.2) ++ w!" has no meaning: " ++ (← tyName a.2) ++
              w!" was bound without a bracket (a Lie algebra has one) and without an order (an ordered set has intervals)")
      set st0
      -- an interval as a set of real numbers
      let l ← asReal (← term f sc none lo)
      let h ← asReal (← term f sc none hi)
      pure (.lam .real .tt (interval (shift 1 0 l) (shift 1 0 h) (.loc 0)), .fn .real .prop)
    -- `(a,b]`, `[a,b)`, `[a,\infty)`, `(-\infty,b]` as a set: of real numbers, or of the
    -- elements of a type that the article binds with an order
    | .ival lo hi lopen ropen => do
      let l ← if isInfty false lo then pure none else some <$> term f sc none lo
      let h ← if isInfty true hi then pure none else some <$> term f sc none hi
      if (l.isNone && !lopen) || (h.isNone && !ropen) then fail E.unsupported
      let tys : List Ty := (l.toList ++ h.toList).map (·.2)
      match tys with
      | Ty.tvar k :: _ =>
        if tys.all (· == .tvar k) then
          if let some r ← orderInterval (.tvar k) (l.map (·.1)) (h.map (·.1)) lopen ropen then return r
        fail E.unsupported
      | _ =>
        let l ← l.mapM asReal
        let h ← h.mapM asReal
        pure (.lam .real .tt (rayTm (l.map (shift 1 0)) (h.map (shift 1 0)) lopen ropen (.loc 0)), .fn .real .prop)
    | .bigop isSum v lo hi body => do
      -- with numeral bounds, the finite sum (product) of the terms
      match constMT lo, constMT hi with
      | some (.num a), some (.num b) => do
        if b < a || b > a + 100 then fail E.unsupported (if isSum then w!"\\sum" else w!"\\prod")
        if (lookupLocal sc v).isSome then fail E.shadow v
        -- each term is the body with the index replaced by its value (terms of a
        -- vocabulary's type: its method `+` or `\cdot`)
        let terms ← (List.range (b - a + 1)).mapM fun k =>
          term f sc pf (MT.substId v (MT.num (a + k)) 64 body)
        let ivs := (← get).vocab.intervals
        if terms.any (fun t => isBase t.2 && !ivs.any (·.ty == t.2)) then
          match terms with
          | t0 :: ts => ts.foldlM (fun acc x => arith (if isSum then .add else .mul) acc x) t0
          | [] => fail E.unsupported
        else
        let terms ← terms.mapM asReal
        match terms with
        | t0 :: ts => pure (ts.foldl (fun acc x => if isSum then .add acc x else .mul acc x) t0, .real)
        | [] => fail E.unsupported
      -- `\sum_{k=a}^{b} e` over the integers between `a` and `b` (integers themselves), and
      -- `\sum_{k=a}^{\infty} e`, the limit of the partial sums (when it exists)
      | _, _ => do
        if (lookupLocal sc v).isSome then fail E.shadow v
        let l ← asReal (← term f sc none lo)
        let isInt (t : Tm) : Tm := .app (.prim .isInt) t
        let sc' : Scope := (v, Ty.real) :: sc
        let bt ← term f sc' (pf.map fun (s, t) => (shift 1 0 s, t)) body
        -- (terms of a vocabulary's type: its method `\sum` or `\prod`)
        let cx ← ownTy bt.2
        let b ← if cx then pure bt.1 else asReal bt
        if isInfty true hi then do
          if !isSum || cx then fail E.unsupported (if isSum then w!"\\sum" else w!"\\prod")
          let lam := Tm.lam .real (.and (isInt (.loc 0)) (.le (shift 1 0 l) (.loc 0))) b
          let conv := Tm.app (.app (.prim .seriesConv) l) lam
          pure (.guard (.and (isInt l) conv) (.app (.app (.prim .series) l) lam), .real)
        else do
          let h ← asReal (← term f sc none hi)
          let lam := Tm.lam .real (.and (isInt (.loc 0))
            (.and (.le (shift 1 0 l) (.loc 0)) (.le (.loc 0) (shift 1 0 h)))) b
          if cx then
            let (s, sty) ← callMethod bt.2 (if isSum then .sum else .prod) [l, h, lam]
            return (.guard (.and (isInt l) (isInt h)) s, sty)
          let p : Prim := if isSum then .finSum else .finProd
          pure (.guard (.and (isInt l) (isInt h)) (.app (.app (.app (.prim p) l) h) lam), .real)
    -- `\lim_{x\to a} e`, `\lim_{x\to\infty} e`, and `\lim_{n\to\infty} a_n` for a sequence
    -- (an index `n`, `m`, `k`, `j`, `i` runs through the natural numbers): the limit within
    -- the points where the expression is defined, when it exists
    | .limit v target body => do
      if (lookupLocal sc v).isSome then fail E.shadow v
      let sc' : Scope := (v, Ty.real) :: sc
      let b ← asReal (← term f sc' (pf.map fun (s, t) => (shift 1 0 s, t)) body)
      let seq := isIndex (← get) v
      if isInfty true target then
        let dom := if seq then Tm.and (.app (.prim .isNat) (.loc 0)) (Tm.defined b) else Tm.defined b
        let D := Tm.lam .real .tt dom
        let F := Tm.lam .real dom b
        pure (.guard (.app (.app (.prim .limTopConv) D) F) (.app (.app (.prim .limTop) D) F), .real)
      else do
        let a ← asReal (← term f sc none target)
        -- (within the domains of the functions, one-sided at an end point)
        let own ← nearDomain f sc' v (shift 1 0 a) body
        let dom := if own.isEmpty then Tm.defined b else conjAll (own ++ (if Tm.defined b == .tt then [] else [Tm.defined b]))
        let D := Tm.lam .real .tt dom
        let F := Tm.lam .real dom b
        pure (.guard (.app (.app (.app (.prim .limAtConv) a) D) F)
          (.app (.app (.app (.prim .limAt) a) D) F), .real)
    | .bound isSup st => do
      -- the `s` with `y ≤ s` for every element `y`, and `s ≤ u` for every such bound `u`
      -- (for `\inf`, the reverse); defined exactly when the bound exists
      let (p, pty) ← values f sc pf (if isSup then w!"supremum" else w!"infimum") (if isSup then w!"\\sup" else w!"\\inf") st
      match pty with
      | .fn ety .prop => do
        if ety != .real then fail E.type
        let le (a b : Tm) : Tm := if isSup then .le a b else .le b a
        let isBound := Tm.all .real (.imp (.app (shift 2 0 p) (.loc 0)) (le (.loc 0) (.loc 1)))
        let isBoundU := Tm.all .real (.imp (.app (shift 3 0 p) (.loc 0)) (le (.loc 0) (.loc 1)))
        let least := Tm.all .real (.imp isBoundU (le (.loc 1) (.loc 0)))
        pure (.the .real (.and isBound least), .real)
      | _ => fail E.type
    | .extr isMax st => do
      -- the element `x` of the set with `y ≤ x` (`x ≤ y`) for every element `y`
      let (p, pty) ← values f sc pf (if isMax then w!"maximum" else w!"minimum") (if isMax then w!"\\max" else w!"\\min") st
      match pty with
      | .fn ety .prop => do
        let xr ← coerce (.loc 1) ety .real
        let yr ← coerce (.loc 0) ety .real
        let bound := if isMax then Tm.le yr xr else Tm.le xr yr
        let body := Tm.and (.app (shift 1 0 p) (.loc 0)) (.all ety (.imp (.app (shift 2 0 p) (.loc 0)) bound))
        pure (.the ety body, ety)
      | _ => fail E.type
    | m => match m with
      | .tuple _ => fail E.finding w!"a tuple $(a,b,…)$ is read only as an interval or as the point of a domain, not as a value"
      | .mapsto .. => fail E.finding w!"a map $x\\mapsto e$ is read only after `the map` or `the function` (its monotonicity, its range) or in a definition"
      | .setCond .. => fail E.finding w!"a set $\\{x : φ\\}$ needs the set its elements are taken from: $\\{x\\in A : φ\\}$"
      | _ => fail E.unsupported
where
  /-- A real number `e` at letters with their ranges, the outer one first: what the range of each says of it, and `e`. -/
  atLetters : Nat → Scope → PF → MT → List (Codes × MT) → M (List Tm × Tm)
    | 0, _, _, _, _ => fail E.unsupported
    | g + 1, sc, pf, e, [] => do pure ([], ← asReal (← term g sc pf e))
    | g + 1, sc, pf, e, (v, d) :: vs => do
      let sc' : Scope := (v, Ty.real) :: sc
      let m ← member g sc' (.loc 0, .real) d
      let ofZ : Bool := match d with | .setOf _ (.id z) _ => z == w!"\\mathbb{Z}" | _ => false
      let m := match declaredInt (← get) v (.loc 0) with
        | .tt => m
        | i => if ofZ then m else .and i m
      let (ds, a) ← atLetters g sc' (pf.map fun (s, t) => (shift 1 0 s, t)) e vs
      pure (m :: ds, a)
  /-- The set below a maximum or a supremum (`name`, `sign`). The values of `e` at several letters, `\max_{1\le i<j\le n} e` and `\sup_{u,v\in A} e`, are {e(u,v) : u ∈ D₁, v ∈ D₂},
  for sets of real numbers: y ↦ ∃ u ∈ D₁, ∃ v ∈ D₂, e = y. -/
  values : Nat → Scope → PF → Codes → Codes → MT → M (Tm × Ty)
    | 0, _, _, _, _, _ => fail E.unsupported
    | g + 1, sc, pf, name, sign, st => do
      let (vs, e) := lettersUnder false 32 st
      if vs.length > 1 then
        notAgain sc name sign vs
        let vs ← wholeUnder sc name vs e
        let (ds, a) ← atLetters g ((w!"", .real) :: sc) none e vs
        return (.lam .real .tt (ds.foldr (fun d p => .ex .real (.and d p)) (.eq a (.loc ds.length))), .fn .real .prop)
      if let .image body v (.setOf (.id _) _ conds) := st then
        if (lookupLocal sc v).isNone then notStray sc (w!"under the " ++ name) [v] conds [body]
      -- (`\max_{1\le l\le n}|x_l|`: an integer)
      let whole ← wholeUnder sc name vs e
      term g sc pf (match whole with | [(v, d)] => .image e v d | _ => st)
  casesRows : Nat → Scope → PF → List (MT × MT) → M (Tm × Ty)
    | 0, _, _, _ => fail E.unsupported
    | _ + 1, _, _, [] => pure (.undef .real, .real)
    | g + 1, sc, pf, (v, c) :: rs => do
      let (vt, ty) ← term g sc pf v
      let vt ← coerce vt ty .real
      -- `\text{otherwise}`: the last row, where no row before it applies
      if let .text _ := c then
        if !rs.isEmpty then fail E.finding w!"in a `cases` display, `otherwise` is the last row"
        return (vt, .real)
      let (ct, cty) ← term g sc pf c
      if cty != .prop then fail E.type
      let (rt, _) ← casesRows g sc pf rs
      pure (.cases ct vt rt, .real)
  /-- A superscript: a family (`\gamma^T`), a transpose, or a power. -/
  supTerm : Nat → Scope → PF → MT → MT → M (Tm × Ty)
    | 0, _, _, _, _ => fail E.unsupported
    | f + 1, sc, pf, b, e => do
      -- `\mathbb{R}^n` as a set with the field `vectors` (`a subset $E$ of $\mathbb{R}^9$`):
      -- the vectors of dimension `n` (`the set of vectors in $\mathbb{R}^n$`)
      if let .id r := b then
        let dimLike : Bool := match e with
          | .id _ | .num _ | .add _ _ | .minus _ _ => true
          | _ => false
        if r == w!"\\mathbb{R}" && dimLike && (Math.markedSet (.sup b e)).isNone then
          let rn := (← get).vocab.notions.find? fun n =>
            (n.name.filterMap fun p => match p with | .w w => some w | _ => none) == [w!"set", w!"of", w!"vectors", w!"in"]
          if let some n := rn then
            if let .fn .real st := n.ty then
              let st0 ← get
              match ← tryCatch (Sum.inl <$> term f sc none e) (fun x => pure (Sum.inr x)) with
              | .inl (et, .real) => return (.app n.value et, st)
              | .inl _ => set st0
              -- (`a compact subset of $\mathbb{R}^n$` with a letter that nothing introduces: the dimension, which the phrase binds)
              | .inr x =>
                set st0
                if (match e with | .id _ => true | _ => false) && (x.code == E.undefined || x.code == E.free) then throw x
      -- `C^{\mathrm{op}}`, `X^{\mathrm{op}}`, `f^{\mathrm{op}}`, `F^{\mathrm{op}}`: the opposite
      -- category, and its objects, morphisms and functors (`oppositeTerm`)
      if isOpSup e then
        if let some r ← oppositeTerm (term f) sc pf b then return r
      -- `f'` of a function of a vocabulary's type to itself (a complex function): at each
      -- point `z` (of the domain of its signature `f\colon U\to\mathbb{C}`), the one `d` that
      -- the vocabulary's derivative relates to `f` and `z`, defined where there is one
      if let .id [39] := e then
        let st0 ← get
        let r ← tryCatch (some <$> term f sc none b) fun _ => pure none
        match r with
        | some (F, .fn a a') =>
          if a == a' && isBase a then
            if let some (c, _) ← method (.fn a a) (.decor [39]) then
              let dom ← match b with
                | .id n => do
                  let st ← get
                  match st.sigDoms.find? (fun (e, g, _, _) => g == n && (e == st.curEnv || st.curProved == some e)) with
                  | some (_, _, d, _) =>
                    let (D, dty) ← term f sc none d
                    if dty == .fn a .prop then pure (Tm.app (shift 1 0 D) (.loc 0)) else pure Tm.tt
                  | none => pure Tm.tt
                | _ => pure Tm.tt
              let dom := match dom with
                | .app (.lam _ .tt .tt) _ => Tm.tt
                | d => d
              return (.lam a dom (.the a (.app (.app (.app c (shift 2 0 F)) (.loc 0)) (.loc 1))), .fn a a)
          set st0
        | _ => set st0
      -- `f'` of a real function that a sentence binds (`Let $f$ be a differentiable function`):
      -- its derivative, defined where `f` is differentiable
      if let (.id n, .id [39]) := (b, e) then
        if let some (i, .fn .real .real) := lookupLocal sc n then
          return (partialFn 1 0 (.loc i) (← derivDomain f sc b), Ty.rfun)
      -- `f''`, `(fg)'`, `(f+g)'`: the derivative of a real function written as an expression
      -- (of the derivative, of a sum or product of functions), defined where it exists
      -- (also of a function that the article defines, `F(x)=\int_a^x f(t)\,dt`, where it defines
      -- no `F'` of its own)
      let globFn : Bool ← match b with
        | .id n => do
          if (lookupLocal sc n).isSome then pure false else
          match symKey (.sup b e) with
          | some k => pure (← lookupGlob k).isNone
          | none => pure true
        | _ => pure false
      if (match e with | .id [39] => true | _ => false) && (!(match b with | .id _ => true | _ => false) || globFn) then
        let st0 ← get
        let r ← tryCatch (some <$> term f sc pf b) fun _ => pure none
        match r with
        | some (d, dty) => if dty == Ty.rfun then return (partialFn 1 0 d (← derivDomain f sc b), Ty.rfun) else set st0
        | none => set st0
      -- `e^x` is `\exp(x)`, unless the article names something `e` (a family `e_t`, which
      -- is written with its subscript, does not name the letter alone)
      let isE ← match b with
        | .id [101] => do
          pure ((lookupLocal sc [101]).isNone && ((← lookupGlob [101]).all fun (_, g) => g.family) &&
            !(← get).unreadMeaning [101] && !(← get).anew.contains [101])
        | .id n => pure (n == w!"\\mathrm e")
        | _ => pure false
      if isE then do
        let a ← term f sc pf e
        if (← ownTy a.2) then callMethod a.2 (.fn w!"\\exp") [a.1]
        else pure (.app (.prim (.realFn .exp)) (← asReal a), .real)
      else
      -- a power of an element of a vocabulary's type: its method, with a natural
      -- exponent (`z^n` with `n ∈ ℕ`; `z^{-n}` is `1/z^n`); the base is read again
      -- below otherwise (the state is restored)
      let st0 ← get
      let bt ← tryCatch (some <$> term f sc pf b) (fun _ => pure none)
      if let some (z, t) := bt then
        if (← ownTy t) then
          -- `A^\top`, `A^T`: a superscript that the type reads as a decoration (the transpose
          -- of a matrix), not as an exponent
          let top : Option Codes := match e with
            | .id n => if [w!"T", w!"\\top", w!"\\intercal", w!"\\mathsf{T}", w!"\\mathrm{T}", w!"\\mathsf T"].contains n
                then some w!"^\\top" else none
            | _ => none
          if let some d := top then
            if (← method t (.decor d)).isSome then return (← callMethod t (.decor d) [z])
          -- `a^*`, `a^{*}`, `a^\ast`: the star of a type that has one (an element of a
          -- C*-algebra), where nothing is named `a^*`
          if (match e with | .id n => n == [42] || n == w!"\\ast" | _ => false) then
            if (← method t (.decor w!"^*")).isSome then return (← callMethod t (.decor w!"^*") [z])
            -- (of an element of a type that the article binds without a star)
            if let .tvar _ := t then
              fail E.finding (w!"the star of an element of " ++ (← tyName t) ++ w!" has no meaning: " ++ (← tyName t) ++
                w!" was bound without a star (a $C^*$-algebra has one), and nothing is named with this star")
          -- (a type with an inverse of its own, such as the elements of a group: `g^{-1}` is
          -- the inverse, `g^{-n}` the inverse of `g^n`)
          if (← method t .inv).isSome then
            if let .neg (.num n) := e then
              let base ← if n == 1 then pure z else do pure (← powLit t z n).1
              return (← callMethod t .inv [base])
          -- `A^{1/2}`, `A^{-1/2}`: the square root that the type has as a notion (a name that
          -- ends with `square root of $v$`: `matrix square root of $v$`), and its inverse
          let half : Option Bool := match e with
            | .frac (.num 1) (.num 2) | .div (.num 1) (.num 2) => some false
            | .neg (.frac (.num 1) (.num 2)) | .neg (.div (.num 1) (.num 2)) | .frac (.neg (.num 1)) (.num 2)
            | .div (.neg (.num 1)) (.num 2) => some true
            | _ => none
          if let some inverse := half then
            let sqrtNotion := (← get).vocab.notions.find? fun nt => nt.ty == .fn t t &&
              ((nt.name.filterMap fun i => match i with | .w w => some w | _ => none).reverse.take 3) == [w!"of", w!"root", w!"square"]
            if let some nt := sqrtNotion then
              let r := Tm.app nt.value z
              let r := match nt.doms.head? with
                | some (some d) => Tm.guard (.app d z) r
                | _ => r
              if !inverse then return (r, t)
              if (← method t .inv).isSome then return (← callMethod t .inv [r])
              return (← arith .div (.num 1, .real) (r, t))
          match e with
          | .num n => return (← powLit t z n)
          | .neg (.num n) => return (← arith .div (.num 1, .real) (← powLit t z n))
          | _ => do
            let p ← asReal (← term f sc pf e)
            -- (an exponent that is an integer and not known to be a natural number, `g^n` for
            -- an integer `n`, `g^{-n}`, `g^{m-n}`, in a type with integer powers (a group): the
            -- integer power, the type's method `@zpow`; a natural exponent keeps the power of
            -- the monoid)
            if (← method t (.fn w!"@zpow")).isSome then
              if (← intExp false 32 e) && !(← intExp true 32 e) then
                let (r, rty) ← callMethod t (.fn w!"@zpow") [z, p]
                return (.guard (.app (.prim .isInt) p) r, rty)
            let (r, rty) ← callMethod t .pow [z, p]
            return (.guard (.app (.prim .isNat) p) r, rty)
      set st0
      -- a symbol whose name carries a star or a numeral as superscript (`\tau^*`, `\Phi^2`)
      let decor ← match symKey (.sup b e), b with
        | some k, .id base => if (lookupLocal sc base).isSome then pure none else lookupGlob k
        | _, _ => pure none
      if let some (h, g) := decor then
        if !g.family then
          let (hd, hty, hdoms) ← withImplicit sc h g
          match pf, hty with
          | some (s, sty), .fn a _ =>
            return ← (if a == sty then applyAll hd hty hdoms [(s, sty)] else pure (hd, hty))
          | _, _ => return (hd, hty)
      -- a decoration that the article defines for the objects of a noun: `C^*`, and with a
      -- number below, `C_1^*` (`For a copula $C$, … $C_1^*(u,v)\coloneqq v-C(1-u,v)$`)
      let star : Option (Codes × MT) := match b, e with
        | .sub x (.num n), .id d =>
          if d == w!"\\top" || d == w!"\\perp" then none
          else some (w!"^" ++ d ++ w!"_" ++ (Nat.toDigits 10 n).map Char.toNat, x)
        -- (`x^+`, `x^-`, `a^\dagger`: a mark that the article defines the same way)
        | x, .id d => if [[42], [43], [45], w!"\\star", w!"\\dagger", w!"\\ddagger", w!"\\circ", w!"\\sharp", w!"\\flat", w!"\\natural"].contains d then
            some (w!"^" ++ d, x) else none
        | _, _ => none
      if let some (k, x) := star then
        if let some (h, g) ← lookupGlob k then
          let st1 ← get
          let r ← tryCatch (do
              let xt ← term f sc none x
              some <$> applyAll (.glob h) g.ty g.doms [xt]) fun _ => do
            set st1
            pure none
          if let some res := r then return res
      -- a family of the article with a numeral above its letter (`T^0_q`, that is, `T_q^0`)
      if let (.sub (.id k) i, .num n) := (b, e) then
        if let some (h, g) := ← lookupGlob (k ++ w!"^" ++ (Nat.toDigits 10 n).map Char.toNat) then
          if g.family then
            let (h0, ty0, doms0) ← withImplicit sc h g
            return ← applyAll h0 ty0 doms0 [← term f sc none i]
      -- a family written with a superscript (`\gamma^T`)
      let fam ← match b, e with
        | .id k, .id d => if d == w!"\\top" || d == w!"\\perp" then pure none else lookupGlob (k ++ w!"^")
        | .id _, .num _ => pure none
        | .id k, _ => lookupGlob (k ++ w!"^")
        | _, _ => pure none
      match fam with
      | some (h, g) => do
        let a ← term f sc none e
        applyAll (.glob h) g.ty g.doms [a]
      | none =>
      -- (`\mathbb{R}^+` that the article does not define)
      if let some msg := Math.markedSet (.sup b e) then fail E.finding msg
      -- `(x-1)^+`, `f(x)^-`: the positive (negative) part of a value that is not a name,
      -- `\max\{x-1,0\}` (`\max\{-f(x),0\}`); a name with `+` or `-` as superscript,
      -- `R^+`, is a name of its own
      let compound := match b with
        | .id _ | .sub _ _ | .hat _ | .num _ | .sup _ _ => false
        | _ => true
      if compound && (e matches .id [43] || e matches .id [45]) then
        term f sc pf (.maxm [if e matches .id [43] then b else .neg b, .num 0])
      else
      match e with
      | .id d =>
        -- `A^c`, `A^{\complement}`: the complement of a set of the vocabulary (a number `c` as
        -- exponent of a number is read as a power below)
        let compl : Option (Tm × Ty) ← if d == w!"\\complement" || d == [99] then do
          let st0 ← get
          let r ← tryCatch (some <$> term f sc pf (.app (.id w!"@the")
            [.text w!"complement", .text w!"of", b])) fun (e : Err) => if e.code == E.stop then throw e else pure none
          if r.isNone then set st0
          pure r
        else pure none
        if let some res := compl then return res
        if d == w!"\\top" || d == w!"\\perp" then do
          -- `U^\perp`, where the article defines no `^\perp`: the orthogonal complement of the
          -- vocabulary (of a subset `U` of an inner product space, in that space)
          if d == w!"\\perp" && (← lookupGlob (w!"^" ++ d)).isNone then
            let st0 ← get
            let r ← tryCatch (some <$> term f sc pf (.app (.id w!"@the")
              [.text w!"orthogonal", .text w!"complement", .text w!"of", b])) fun _ => pure none
            if let some res := r then return res
            set st0
          let (h, g) ← liftO (← lookupGlob (w!"^" ++ d)) E.undefined (w!"^" ++ d)
          let x ← term f sc pf b
          applyAll (.glob h) g.ty g.doms [x]
        else do
          -- (`x^+`, `x^*` that nothing defines: a name of its own)
          if [[42], [43], [45]].contains d then
            fail E.undefined (((symKey b).map (· ++ w!"^" ++ d)).getD d)
          let a ← asReal (← term f sc pf b)
          let p ← asReal (← term f sc pf e)
          powTm a p (!quotientExp e && (indexExp e || (mtIds 32 e).any (← get).letters.contains))
      | .num n => do
        let a ← asReal (← term f sc pf b)
        pure (.powNat a n, .real)
      -- `x^{-2}` is `1/x^2`: defined for `x ≠ 0`, whatever its sign
      | .neg (.num n) => do
        -- (`U^{-1}`: the set of the inverses of a set of a group, of the vocabulary)
        let inv : Option (Tm × Ty) ← if n == 1 then do
          let st0 ← get
          let r ← tryCatch (some <$> term f sc pf (.app (.id w!"@the")
            [.text w!"set", .text w!"of", .text w!"inverses", .text w!"of", b])) fun _ => pure none
          if r.isNone then set st0
          pure r
        else pure none
        if let some res := inv then return res
        let a ← asReal (← term f sc pf b)
        pure (.div (.num 1) (if n == 1 then a else .powNat a n), .real)
      | _ => do
        let a ← asReal (← term f sc pf b)
        let p ← asReal (← term f sc pf e)
        powTm a p (!quotientExp e && (indexExp e || (mtIds 32 e).any (← get).letters.contains))
  head : Nat → Scope → MT → M (Tm × Ty × List (Option Tm))
    | 0, _, _ => fail E.unsupported
    | g + 1, sc, hd =>
      match hd with
      | .id n =>
        match lookupLocal sc n with
        | some (i, t) => do
          -- (a function variable on a class of the article: its arguments are members)
          let st ← get
          let dom := (st.varDoms.find? fun (e, k, _) =>
            k == n && (e == st.curEnv || st.curProved == some e)).map (·.2.2)
          match dom, t with
          | some p, .fn _ _ => pure (.loc i, t, [some p])
          | _, _ => pure (.loc i, t, [])
        | none => do
          -- the distribution function of the first variable of a random pair
          let stR ← get
          let dfHead : Option (Tm × Ty × List (Option Tm)) := match stR.randomPair, lookupLocal sc w!"\\mathbb{P}" with
            | some (e, _, _, some dfN, _, _), some (li, .fn (.fn .real (.fn pt .prop)) .real) =>
              if dfN == n && (e == stR.curEnv || stR.curProved == some e) then
                (stR.vocab.intervals.find? fun iv => iv.ty == pt && iv.pairDf.isSome).bind fun iv =>
                  iv.pairDf.map fun d => (Tm.app (.const d) (.loc li), Ty.fn .real .real, [none])
              else none
            | _, _ => none
          if let some h := dfHead then return h
          if (← lookupGlob n).isNone then standardMeaning n
          match ← lookupGlob n, builtinFn n with
          | none, some b => pure b
          | _, _ =>
          -- a function of the vocabulary (`\sinh` of the field `hyperbolic`): a symbol
          -- whose constant is a function
          let gl? ← lookupGlob n
          let anew := (← get).anew
          let symbols := (← get).vocab.symbols.filter fun s => !anew.contains s.sym
          let sym : Option (Nat × Symbol) := match gl? with
            | some _ => none
            | none => (symbols.find? (·.sym == n)).bind fun s => match s.const, s.ty with
              | some i, .fn _ _ => some (i, s)
              | _, _ => none
          -- (with the domains of its arguments: `\arcsin` on `[-1,1]`)
          if let some (i, s) := sym then return (.const i, s.ty, s.doms) else
          let (i, gl) ← liftO (← lookupGlob n) E.undefined n
          -- (a function with implicit parameters, `f(t)\coloneqq\frac tc` among the
          -- variables of a result, takes them from the scope)
          withImplicit sc i gl
      -- `x_n` for a sequence `x` of the scope: `x(n)`
      | .sub (.id key) i =>
        -- a bound variable with a subscript in its name (`B_I` of a convention): a number
        -- before parentheses is a factor
        match (symKey hd).bind (lookupLocal sc ·) with
        | some (j, t) => pure (.loc j, t, [])
        | none => do
        -- (a member of a family of the result, `a_n(v)`: defined at the indices, `subTm`)
        let stF ← get
        if (lookupLocal sc key).isSome &&
            stF.families.any (fun (e, k, _, _) => k == key && (e == stF.curEnv || stF.curProved == some e)) then
          let (t, ty) ← term g sc none hd
          pure (t, ty, [])
        else
        -- (not for a function: `$f_t(x)$` beside `$f$` is what the article defines as `$f_t$`, `hasTerms`. A sequence of points of an interval that is a
        -- type of the vocabulary, as `U` in `\mathbb{E}_C[U_1]`, has terms, too)
        let beside ← besideFamily key
        let own : Option (Nat × Ty) := match lookupLocal sc key with
          | some (j, .fn a b) =>
            -- (`$\gamma_n(x)$` for a divided power structure `$(\gamma_n)$`, whose values are maps of a structure: no product)
            let ofMaps : Bool := match b with | .fn t _ => t != .real | _ => false
            if beside || (a == .real && !ofMaps && !hasTerms stF key && !stF.vocab.intervals.any (·.ty == b)) then none else some (j, .fn a b)
          | o => o
        match own with
        | some (j, .fn .real b) => do
          let a ← asReal (← term g sc none i)
          pure (.app (.loc j) a, b, [])
        -- (`A_i(x)` for a family of maps indexed by the elements of a type of the article)
        | some (j, .fn it b) => do
          let (ti, tty) ← term g sc none i
          if tty != it then fail E.type
          pure (.app (.loc j) ti, b, [])
        | _ => do
        -- a constant with a subscript (`z_-`), unless the index is a variable
        let ck ← subConstKey sc hd i
        let c ← match ck with
          | some k => lookupGlob k
          | none => pure none
        match c with
        | some (h, gl) =>
          if gl.family then fail E.unsupported key else withImplicit sc h gl
        | none =>
        -- `\eta_-` is a symbol of its own: a sign is not an index
        let sign := match i with | .id [c] => c == 43 || c == 45 || c == 42 | _ => false
        if sign then fail E.undefined ((symKey hd).getD key)
        -- `h_1` for a symbol `h_t` defined among the variables of a result with the implicit
        -- parameter `t`: that definition at `t=1`
        if (← lookupFam key).isNone then
          let st ← get
          let cands := st.globs.zipIdx.filter fun (gl, j) => visibleIn st j && !gl.family &&
            gl.key.length > key.length + 1 && gl.key.take (key.length + 1) == key ++ [95]
          for (gl, j) in cands do
            let x := gl.key.drop (key.length + 1)
            let ns := (st.implicits.lookup j).getD []
            if ns.contains x then
              let mut args : List (Tm × Ty) := []
              for n in ns do
                match lookupLocal sc n with
                | some (k, t) =>
                  if n == x then
                    let (v, vt) ← term g sc none i
                    args := args ++ [(← coerce v vt t, t)]
                  else
                    notHidden sc j n k
                    args := args ++ [(.loc k, t)]
                | none => fail E.free n
              return ← applyAllD (.glob j) gl.ty gl.doms args
        let isLetter : Bool := (lookupLocal sc key).isSome
        let (h, gl) ← liftO (← lookupFam key) E.undefined (match i with | .num _ => (symKey hd).getD key | _ => if isLetter then (symKey hd).getD key else key)
        -- (`$f_2(x)$` where the article defines only `$f$`)
        if !gl.family then fail E.undefined ((symKey hd).getD key)
        -- (a family with several subscripts, `C_{r,g}`, at all of them)
        let as ← match i with
          | .tuple xs => if gl.family && gl.indices == xs.length then xs.mapM (term g sc none) else fail E.unsupported key
          | _ => do pure [← term g sc none i]
        let (h0, ty0, doms0) ← withImplicit sc h gl
        -- (the domains of the arguments that follow may speak about the index: `g_c(t)`
        -- for `t\in[0,c]`)
        applyAllD h0 ty0 doms0 as
      -- a family written with a sub- and a superscript (`R_b^-`, `T^0_q`)
      | .sup (.sub (.id key) i) sup => do
        let s ← match sup with
          | .id s => pure s
          | .num n => pure ((Nat.toDigits 10 n).map Char.toNat)
          | _ => fail E.unsupported
        let k := key ++ w!"^" ++ s
        match ← lookupGlob k with
        | some (h, gl) =>
          if !gl.family then fail E.unsupported k
          let a ← term g sc none i
          let (h0, ty0, doms0) ← withImplicit sc h gl
          applyAllD h0 ty0 doms0 [a]
        | none =>
          -- (`q_n'(x)` of a family that the article defines without a `q'` of its own: the
          -- derivative of its member, a function)
          if s != [39] then fail E.undefined k
          let (t, ty) ← term g sc none hd
          pure (t, ty, [])
      -- a definition applied to some of its arguments, and the result to the others
      -- (`K_f(t)` for `We write $K_f$ for the moment generating function of $f$.`): the
      -- domains of the arguments that follow come with it
      | .app (.id n) as => do
        if (lookupLocal sc n).isNone && (← lookupGlob n).isSome then
          let (h, hty, doms) ← head g sc (.id n)
          let xs ← as.mapM (term g sc none)
          applyAllD h hty doms xs
        else
          let (t, ty) ← term g sc none hd
          pure (t, ty, [])
      | _ => do
        let (t, ty) ← term g sc none hd
        pure (t, ty, [])
  /-- The value of an expression `m` of functions of a number at `t`, `f(t)+g(t)` for `f+g` and `2f(t)-1` for `2f-1`, and whether there is a
  function in it. A product with an operator, `(Tf)(x)`, is not one of values: it is a function by itself, `top` where it is all of `m`. -/
  valueAt : Nat → Scope → Bool → MT → MT → M (MT × Bool)
    | 0, _, _, _, _ => fail E.unsupported
    | g + 1, sc, top, m, t => do
      let ofNumbers (ty : Ty) : M Bool := match ty with
        | .fn d .real => do pure (d == .real || (← intervalOf d).isSome)
        | _ => pure false
      match m with
      | .add a b => do
        let a ← valueAt g sc false a t
        let b ← valueAt g sc false b t
        pure (.add a.1 b.1, a.2 || b.2)
      | .minus a b => do
        let a ← valueAt g sc false a t
        let b ← valueAt g sc false b t
        pure (.minus a.1 b.1, a.2 || b.2)
      | .mul a b => do
        let ta ← tryCatch (do pure (some (← term g sc none a).2)) fun _ => pure none
        let tb ← tryCatch (do pure (some (← term g sc none b).2)) fun _ => pure none
        let value (ty : Option Ty) : M Bool := match ty with
          | some .real => pure true
          | some ty => ofNumbers ty
          | none => pure false
        if (← value ta) && (← value tb) then
          let a ← valueAt g sc false a t
          let b ← valueAt g sc false b t
          pure (.mul a.1 b.1, a.2 || b.2)
        else
          let (_, ty) ← term g sc none m
          pure (if !top && (← ofNumbers ty) then (.mul m (.app (.id w!"@paren") [t]), true) else (m, false))
      | .div a b => do
        let a ← valueAt g sc false a t
        let b ← valueAt g sc false b t
        pure (.div a.1 b.1, a.2 || b.2)
      | .frac a b => do
        let a ← valueAt g sc false a t
        let b ← valueAt g sc false b t
        pure (.frac a.1 b.1, a.2 || b.2)
      | .neg a => do
        let a ← valueAt g sc false a t
        pure (.neg a.1, a.2)
      | .abs a => do
        let a ← valueAt g sc false a t
        pure (.abs a.1, a.2)
      | .app (.id [64, 112, 97, 114, 101, 110]) [a] => valueAt g sc top a t
      | _ => do
        let (_, ty) ← term g sc none m
        pure (if ← ofNumbers ty then (.app m [t], true) else (m, false))
  /-- `A\cup B` (sets of the same kind) and `A\times B` (sets of numbers; a number
  is the set containing it). -/
  setOp : Nat → Scope → PF → Codes → MT → MT → M (Tm × Ty)
    | 0, _, _, _, _, _ => fail E.unsupported
    | g + 1, sc, pf, op, x, y => do
      let a ← term g sc pf x
      let b ← term g sc pf y
      -- a number beside a set of numbers is the set of that number (`\mathbb{R}\setminus\{0\}`)
      let single (p q : Tm × Ty) : Tm × Ty :=
        if p.2 == .real && q.2 == .fn .real .prop && op != w!"\\times" then
          (.lam .real .tt (.eq (.loc 0) (shift 1 0 p.1)), .fn .real .prop) else p
      let (a, b) := (single a b, single b a)
      -- `A\cup B`, `A\cap B`, `A\setminus B`
      let comb (p q : Tm) : Tm :=
        if op == w!"\\cup" then .or p q
        else if op == w!"\\cap" then (if isTrue p then q else .and p q)
        else (if isTrue p then .not q else .and p (.not q))
      -- (`A\setminus\{0\}`, `A\cap\{0\}` for a set of vectors or of matrices: without the zeros, the zeros alone)
      let zeros (p q : Tm × Ty) : M (Tm × Ty) := do match p.2, q with
        | .fn t .prop, (.lam .real .tt (.eq (.loc 0) (.num 0)), .fn .real .prop) => match ← zeroLike t with
          | some z => pure (.lam t .tt (.eq (.loc 0) (betaAll z [.loc 0])), p.2)
          | none => pure q
        | _, _ => pure q
      let (a, b) ← if op == w!"\\setminus" || op == w!"\\cap" then (do pure (← zeros b a, ← zeros a b) : M ((Tm × Ty) × (Tm × Ty))) else pure (a, b)
      -- (a set of numbers beside a set of points of an interval type: the points in it)
      let (a, b) ← (do
        if a.2 == b.2 then return (a, b)
        let pointSet (t : Ty) : M Bool := do
          match t with
          | .fn d .prop => pure (← intervalOf d).isSome
          | .fn d (.fn e .prop) => pure (d == e && (← intervalOf d).isSome)
          | _ => pure false
        if ← pointSet a.2 then
          return (a, ((← tryCatch (coerce b.1 b.2 a.2) fun _ => pure b.1), a.2))
        if ← pointSet b.2 then
          return (((← tryCatch (coerce a.1 a.2 b.2) fun _ => pure a.1), b.2), b)
        pure (a, b) : M ((Tm × Ty) × (Tm × Ty)))
      if op == w!"\\cup" || op == w!"\\cap" || op == w!"\\setminus" then
        if a.2 != b.2 then fail E.type
        match a.2 with
        | .fn t1 .prop =>
          pure (.lam t1 .tt (comb (.app (shift 1 0 a.1) (.loc 0)) (.app (shift 1 0 b.1) (.loc 0))), a.2)
        | .fn t1 (.fn t2 .prop) =>
          let ap := Tm.app (.app (shift 2 0 a.1) (.loc 1)) (.loc 0)
          let bp := Tm.app (.app (shift 2 0 b.1) (.loc 1)) (.loc 0)
          pure (.lam t1 .tt (.lam t2 .tt (comb ap bp)), a.2)
        | _ => fail E.type
      -- `2\times3`: a product of numbers
      else if a.2 == .real && b.2 == .real then pure (.mul a.1 b.1, .real)
      else do
        -- `N_1\times[0,1]` for a set `N_1` of points of an interval type: a set of pairs of
        -- points
        let ptOf (t : Ty) : M (Option Ty) := do
          match t with
          | .fn d .prop => if (← intervalOf d).isSome then pure (some d) else pure none
          | _ => pure none
        if let some d ← (do match ← ptOf a.2 with | some d => pure (some d) | none => ptOf b.2) then
          let sa ← coerce a.1 a.2 (.fn d .prop)
          let sb ← coerce b.1 b.2 (.fn d .prop)
          return (.lam d .tt (.lam d .tt (.and (.app (shift 2 0 sa) (.loc 1)) (.app (shift 2 0 sb) (.loc 0)))),
            .fn d (.fn d .prop))
        let set1 (p : Tm × Ty) : M Tm := do
          match p.2 with
          | .fn .real .prop => pure p.1
          | _ => do
            let v ← asReal p
            pure (.lam .real .tt (.eq (.loc 0) (shift 1 0 v)))
        let sa ← set1 a
        let sb ← set1 b
        pure (.lam .real .tt (.lam .real .tt (.and (.app (shift 2 0 sa) (.loc 1)) (.app (shift 2 0 sb) (.loc 0)))),
          .fn .real (.fn .real .prop))
  chainRest : Nat → Scope → PF → MT → List (Rel × MT) → M (Tm × Ty)
    | 0, _, _, _, _ => fail E.unsupported
    | f + 1, sc, pf, x, rest => do
      -- the implied constant of `\ll`, `\gg` and `O(…)`, placed by the article's convention
      let implied : M Tm := match lookupLocal sc w!"@ll" with
        | some (i, _) => pure (.loc i)
        | none => fail E.finding w!"\\ll, \\gg and O(…) need a convention for their implied constants: say what they may depend on (Implied constants are absolute. Implied constants may depend on $k$.)"
      -- `A=O(B)`: `|A|\le C|B|`
      match rest with
      | [(.eq, .app (.id [79]) [b])] =>
        if (lookupLocal sc [79]).isSome || (← lookupGlob [79]).isSome then fail E.unsupported else do
        let c ← implied
        let a ← asReal (← term f sc pf x)
        let b ← asReal (← term f sc pf b)
        pure (.le (.abs a) (.mul c (.abs b)), .prop)
      | _ =>
      -- `F_{\{1\}}(x_1)=2x_1-1`: a kernel as a function of the terms of a sequence `x`, for
      -- every sequence
      -- (`\beta(M_1)` of a defined family `M_r` is no kernel)
      let asKernel : Option (MT × Codes) ← match x with
        | .app h args => match kernelPattern args with
          | some v =>
            -- (the terms `x_1`, `x_2` must not be bound as variables of their own)
            let boundTerm := args.any fun a => match a with
              | .sub (.id x) (.num n) => (lookupLocal sc (x ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)).isSome
              | _ => false
            if !boundTerm && (lookupLocal sc v).isNone && (← lookupGlob v).isNone && (← lookupFam v).isNone
            then pure (some (h, v)) else pure none
          | none => pure none
        | _ => pure none
      let seqT := ((← get).vocab.intervals.find? (·.sampleExp.isSome)).map fun iv => Ty.fn .real iv.ty
      match asKernel, seqT with
      | some (h, v), some st =>
        let (p, _) ← chainRest f ((v, st) :: sc) (pf.map fun (s, t) => (shift 1 0 s, t)) (.app h [.id v]) rest
        pure (.all st p, .prop)
      | _, _ =>
      -- `(a,b)\in S`: a pair (a triple, …) in a set of pairs, a set of the scope, of the
      -- article, or one built from such (`A\times B`): `S` holds of the components
      if let (.tuple xs, [(rel, dom)]) := (x, rest) then
        let isSet := match dom with | .tuple _ | .interval .. | .ival .. => false | _ => true
        if isSet && xs.length ≥ 2 && (rel == .mem || rel == .nmem) then
          let st0 ← get
          let d ← tryCatch (some <$> term f sc pf dom) fun _ => do set st0; pure none
          if let some (p, pty) := d then
            let rec argTys : Nat → Ty → List Ty
              | 0, _ => []
              | k + 1, .fn a b => a :: argTys k b
              | _ + 1, _ => []
            let rec resTy : Nat → Ty → Ty
              | 0, t => t
              | k + 1, .fn _ b => resTy k b
              | _ + 1, t => t
            let tys := argTys xs.length pty
            if tys.length == xs.length && resTy xs.length pty == .prop then
              let as ← (xs.zip tys).mapM fun (e, t) => do
                let (v, vt) ← term f sc pf e
                coerce v vt t
              let holds := as.foldl Tm.app p
              return (if rel == .nmem then .not holds else holds, .prop)
          set st0
      -- (`x\in(a,b)`, `x\in(a,\infty)` of an element of a type that the article binds with an
      -- order: the open interval, which as a term of its own is a pair)
      if let [(.mem, .tuple [lo, hi])] := rest then
        let st0 ← get
        if let some a ← tryCatch (some <$> term f sc pf x) (fun _ => do set st0; pure none) then
          if let .tvar _ := a.2 then
            return (← member f sc a (.tuple [lo, hi]), .prop)
        set st0
      let ts ← (x :: rest.map (·.2)).mapM (term f sc pf)
      let rels := rest.map (·.1)
      loneNumbers (x :: rest.map (·.2)) rels (ts.map (·.2))
      -- (`$f=g$` of two functions on `D`, `$f\equiv0$`: at every point of `D`)
      if let ([p, q], [(r, y)]) := (ts, rest) then
        if let some t ← fnEquation (member f) sc r x p y q then return (t, .prop)
      if rels.any (· == .mem) then
        match x, rest with
        | _, [(.mem, dom)] => do
          let a ← term f sc pf x
          let p ← member f sc a dom
          pure (p, .prop)
        | _, _ => fail E.unsupported
      else
      -- `\ker\varphi=\{1\}`: a set of elements of a vocabulary's type and a finite set of
      -- numbers, which are its elements (`1` the identity)
      let finEls (t : Ty) (xs : List MT) : M Tm := do
        let es ← xs.mapM fun e => do let (v, vt) ← term f ((w!"", t) :: sc) pf e; coerce v vt t
        let some m ← method t .eq | fail E.type
        let mem := es.map fun e => Tm.app (Tm.app m.1 (.loc 0)) e
        pure (Tm.lam t .tt (mem.foldr (fun p acc => if acc == .not .tt then p else .or p acc) (.not .tt)))
      match ts, rels, rest with
      | [a, _], [.eq], [(_, .finset xs)] =>
        match a.2 with
        | .fn t .prop =>
          if (← ownTy t) && (← method t .eq).isSome then
            return (setEq a.2 a.1 (← finEls t xs), .prop)
          else pure ()
        | _ => pure ()
      | _, _, _ => pure ()
      -- set equality between predicates
      match ts, rels with
      | [a, b], [.eq] =>
        if isPredTy a.2 && a.2 == b.2 then pure (setEq a.2 a.1 b.1, .prop)
        -- `K=\{1\}` of a set of elements of a type that the article binds: the numerals as
        -- elements of the type
        else if numeralsFor b a then pure (setEq a.2 a.1 (← coerce b.1 b.2 a.2), .prop)
        else if numeralsFor a b then pure (setEq b.2 (← coerce a.1 a.2 b.2) b.1, .prop)
        else do pure (← relTm .eq a b, .prop)
      | _, _ => do
        let rec pairs : List (Tm × Ty) → List Rel → M (List Tm)
          | a :: b :: more, r :: rs => do
            -- (`x\sim y` for a relation that the article has bound as the symbol)
            -- (… or that it has defined as an object, `Define a relation $\sim$ on $X$ by …`)
            let sym : Option Codes := match r with
              | .sim => some w!"\\sim"
              | .named n => some n
              | _ => none
            let bound : Option (Tm × Ty × Ty) ← match sym with
              | none => pure none
              | some sym =>
              match lookupLocal sc sym with
              | some (i, .fn t1 (.fn t2 .prop)) => pure (some (Tm.loc i, t1, t2))
              | some _ => pure none
              | none => do
                match ← lookupGlob sym with
                | some (i, gl) =>
                  let (p, pty, _) ← withImplicit sc i gl
                  match pty with
                  | .fn t1 (.fn t2 .prop) => pure (some (p, t1, t2))
                  | _ => pure none
                | none => pure none
            let p ← if let some (rt, t1, t2) := bound then do
                pure (Tm.app (.app rt (← coerce a.1 a.2 t1)) (← coerce b.1 b.2 t2))
              else if r == .eq && isPredTy a.2 && a.2 == b.2 then pure (setEq a.2 a.1 b.1)
              -- `A\ll B`: `|A|\le CB`; `A\gg B`: `|B|\le CA`
              else if r == .ll then do pure (.le (.abs (← asReal a)) (.mul (← implied) (← asReal b)))
              else if r == .gg then do pure (.le (.abs (← asReal b)) (.mul (← implied) (← asReal a)))
              -- `A\asymp B`: `|A|\le CB` and `|B|\le CA`
              else if r == .asymp then do
                let c ← implied
                pure (.and (.le (.abs (← asReal a)) (.mul c (← asReal b))) (.le (.abs (← asReal b)) (.mul c (← asReal a))))
              else relTm r a b
            let ps ← pairs (b :: more) rs
            pure (p :: ps)
          | _, _ => pure []
        pure (conjAll (← pairs ts rels), .prop)
  /-- The components of a field expression at the point `pt` (its coordinates): a
  field (`u` gives `u_1(pt),…`), a field applied to a point (`u(x,t)`), sums,
  differences and multiples, `\partial_t u`, `\partial_i u`, `\Delta u` (in the
  spatial coordinates), `\nabla p`, `\nabla\cdot u`, `\operatorname{div}u` and
  `(u\cdot\nabla)v`. A real number has one component. -/
  fieldAt : Nat → Scope → List Tm → MT → M (List Tm)
    | 0, _, _, _ => fail E.unsupported
    | g + 1, sc, pt, m => do
      let st ← get
      -- the components of a field, as functions of the coordinates
      let comps (n : Codes) (i : FieldInfo) : M (List Tm) := do
        let (F, _, _) ← head g sc (.id n)
        pure (if 1 < i.dim then (List.range i.dim).map fun k => Tm.app F (.num (k + 1)) else [F])
      let isField (m : MT) : Option (Codes × FieldInfo) := match m with
        | .id n => (st.fields.lookup n).map (n, ·)
        | _ => none
      let isOp (m : MT) (op : Codes) : Bool := match m with | .id n => n == op | _ => false
      match m with
      | .id n =>
        match st.fields.lookup n with
        | some i => do pure ((← comps n i).map (applyN · pt))
        | none => do pure [← asReal (← term g sc none m)]
      | .app (.id n) args =>
        match st.fields.lookup n with
        | some i => do
          -- the arguments, a point `x` of `\mathbb{R}^3` standing for its coordinates
          let xs ← args.mapM fun a => do
            match a with
            | .id v =>
              match lookupLocal sc (v ++ w!"#1") with
              | some _ => (List.range i.space).mapM fun k => do
                  let some (j, _) := lookupLocal sc (v ++ w!"#" ++ (Nat.toDigits 10 (k + 1)).map Char.toNat)
                    | fail E.undefined v
                  pure (Tm.loc j)
              | none => pure [← asReal (← term g sc none a)]
            | _ => pure [← asReal (← term g sc none a)]
          pure ((← comps n i).map (applyN · xs.flatten))
        | none => do pure [← asReal (← term g sc none m)]
      | .add a b => do pure (List.zipWith Tm.add (← fieldAt g sc pt a) (← fieldAt g sc pt b))
      | .minus a b => do pure (List.zipWith Tm.sub (← fieldAt g sc pt a) (← fieldAt g sc pt b))
      | .neg a => do pure ((← fieldAt g sc pt a).map Tm.neg)
      | .mul .. =>
        let fs := mulFactors 16 m
        match fs with
        -- `(u\cdot\nabla)v`: `∑ⱼ uⱼ ∂ⱼvᵢ`
        | [u, nab, v] =>
          match isField u, isOp nab w!"\\nabla", isField v with
          | some (un, ui), true, some (vn, vi) => do
            if ui.dim != ui.space then fail E.type
            let us ← comps un ui
            let vs ← comps vn vi
            pure (vs.map fun vc => sumAll ((List.range ui.space).map fun j =>
              Tm.mul (applyN (us.getD j (.num 0)) pt) (partialAt j vc pt (vi.doms[j]?).join)))
          | _, _, _ => factorsAt g sc pt fs
        | _ => factorsAt g sc pt fs
      | _ => do pure [← asReal (← term g sc none m)]
  /-- A product of factors at a point: operators (`\partial_t`, `\Delta`, `\nabla`,
  `\operatorname{div}`) applied to the field after them, and real factors. -/
  factorsAt : Nat → Scope → List Tm → List MT → M (List Tm)
    | 0, _, _, _ => fail E.unsupported
    | g + 1, sc, pt, fs => do
      let st ← get
      match fs with
      | [] => pure [.num 1]
      | [m] => fieldAt g sc pt m
      | op :: rest =>
        let field : Option (Codes × FieldInfo) := match rest with
          | [.id n] => (st.fields.lookup n).map (n, ·)
          | _ => none
        let isOp (op' : Codes) : Bool := match op with | .id n => n == op' | _ => false
        match field with
        | some (n, i) => do
          let (F, _, _) ← head g sc (.id n)
          let cs := if 1 < i.dim then (List.range i.dim).map fun k => Tm.app F (.num (k + 1)) else [F]
          let k := i.coords
          -- derivatives within the domain of each coordinate
          let dj (j : Nat) : Option Tm := (i.doms[j]?).join
          if isOp w!"\\nabla" then
            -- the gradient of a real field (in the spatial coordinates)
            if 1 < i.dim then fail E.unsupported else
            pure ((List.range i.space).map fun j => partialAt j F pt (dj j))
          else if isOp w!"div" || isOp w!"\\operatorname{div}" || isOp w!"\\divergence" then do
            if i.dim != i.space then fail E.type
            pure [sumAll ((List.range i.space).map fun j => partialAt j (cs.getD j (.num 0)) pt (dj j))]
          else
          match derivOps 8 op with
          | some ops => do
            -- the coordinate of an operator (`none`: the spatial Laplacian)
            let coord (o : Option MT) : M (Option Nat) := match o with
              | some (.id t) => if t == w!"t" && i.time then pure (some (k - 1)) else fail E.unsupported
              | some (.num j) => if 1 ≤ j && j ≤ i.space then pure (some (j - 1)) else fail E.type
              | none => pure none
              | _ => fail E.unsupported
            -- the inner operators as functions, the outermost at the point
            let some (outer, inner) := (match ops with | o :: os => some (o, os) | [] => none) | fail E.unsupported
            let mut out := cs
            for o in inner.reverse do
              match ← coord o with
              | some j => out := out.map (partialFn k j · (dj j))
              | none =>
                out := out.map fun c => (List.range k).foldl (fun acc _ => Tm.lam .real .tt acc)
                  (sumAll ((List.range i.space).map fun j =>
                    partialAt j (partialFn k j (shift k 0 c) (dj j)) ((List.range k).map fun l => .loc (k - 1 - l)) (dj j)))
            match ← coord outer with
            | some j => pure (out.map fun c => partialAt j c pt (dj j))
            | none => pure (out.map fun c => sumAll ((List.range i.space).map fun j => partialAt j (partialFn k j c (dj j)) pt (dj j)))
          | none => do
            let a ← asReal (← term g sc none op)
            pure ((← fieldAt g sc pt (.id n)).map (Tm.mul a))
        | none => do
          -- a real factor
          let a ← asReal (← term g sc none op)
          pure ((← factorsAt g sc pt rest).map (Tm.mul a))
  /-- An equation between fields: at every point of their domain, componentwise
  (`0` is the zero vector). `u(\cdot,0)=0`: at every point of space, at time `0`. -/
  fieldEq : Nat → Scope → MT → MT → M (Tm × Ty)
    | 0, _, _, _ => fail E.unsupported
    | g + 1, sc, x, y => do
      let st ← get
      let fsAll := fieldsIn st.fields 16 x ++ fieldsIn st.fields 16 y
      -- a slice `u(\cdot,s)`: the `\cdot` is the spatial point
      let slice : Option (Codes × FieldInfo × List MT) := match x with
        | .app (.id n) args =>
          if args.any (fun a => match a with | .id c => c == w!"\\cdot" | _ => false) then
            (st.fields.lookup n).map fun i => (n, i, args)
          else none
        | _ => none
      let compare (ls rs : List Tm) : M Tm := do
        let rs := if rs.length == 1 && ls.length > 1 then List.replicate ls.length (rs.getD 0 (.num 0)) else rs
        if ls.length != rs.length then fail E.type
        pure (conjAll (List.zipWith Tm.eq ls rs))
      match slice, fsAll with
      | some (n, i, args), _ => do
        -- ∀ spatial point, the field at it and the other arguments
        let k := i.space
        let sc' : Scope := ((List.range k).map fun j => (w!"@x" ++ (Nat.toDigits 10 j).map Char.toNat, Ty.real)).reverse ++ sc
        let pt : List Tm := (List.range k).map fun j => .loc (k - 1 - j)
        let rest ← (args.filter fun a => match a with | .id c => c != w!"\\cdot" | _ => true).mapM fun a => do
          asReal (← term g sc' none a)
        let (F, _, _) ← head g sc' (.id n)
        let ls := if 1 < i.dim then (List.range i.dim).map (fun c => applyN (Tm.app F (.num (c + 1))) (pt ++ rest))
          else [applyN F (pt ++ rest)]
        let rs ← fieldAt g sc' pt y
        let body ← compare ls rs
        let guard := conjAll (((i.doms.take k).zip pt).filterMap fun (d, p) => d.map (Tm.app · p))
        let body := if guard == .tt then body else .imp guard body
        pure ((List.range k).foldl (fun acc _ => Tm.all .real acc) body, .prop)
      | none, (_, i) :: _ => do
        let k := i.coords
        let sc' : Scope := ((List.range k).map fun j => (w!"@x" ++ (Nat.toDigits 10 j).map Char.toNat, Ty.real)).reverse ++ sc
        let pt : List Tm := (List.range k).map fun j => .loc (k - 1 - j)
        let ls ← fieldAt g sc' pt x
        let rs ← fieldAt g sc' pt y
        let body ← compare ls rs
        let guard := conjAll ((i.doms.zip pt).filterMap fun (d, p) => d.map (Tm.app · p))
        let body := if guard == .tt then body else .imp guard body
        pure ((List.range k).foldl (fun acc _ => Tm.all .real acc) body, .prop)
      | none, [] => do
        -- vectors at given points (`u(x,t)=0`)
        let ls ← fieldAt g sc [] x
        let rs ← fieldAt g sc [] y
        pure (← compare ls rs, .prop)
  /-- A norm: `\lVert v\rVert` of a vector (Euclidean), or with a space
  `\lVert u(t)\rVert_{L^2(\mathbb{R}^3)}`, `\lVert u(t)\rVert_{L^\infty}` of a field at a time
  (over space; the Euclidean norm of its value at each point). -/
  normTm : Nat → Scope → PF → MT → Option MT → M (Tm × Ty)
    | 0, _, _, _, _ => fail E.unsupported
    | f + 1, sc, _, x, none => do
      let vals ← fieldAt f sc [] x
      usualSign markNorm w!"the usual norm of vectors"
      pure (.app (.app (.prim .rpow) (sumAll (vals.map fun v => Tm.mul v v))) (.div (.num 1) (.num 2)), .real)
    | f + 1, sc, pf, x, some space => do
      let st ← get
      let p : Option Bool := match space with
        | .mul (.sup (.id l) e) _ | .sup (.id l) e =>
          if l != [76] then none else match e with
            | .num 2 => some true
            | .id i => if i == w!"\\infty" then some false else none
            | _ => none
        | _ => none
      let some isL2 := p | fail E.finding w!"a norm other than \\|u(t)\\|_{L^2} and \\|u(t)\\|_{L^\\infty} of a field: the norm of this space is not in the vocabulary"
      -- the field, at the given time, as a function of the spatial coordinates
      let (u, targs) ← match x with
        | .app (.id u) as => pure (u, as)
        | .id u => pure (u, [])
        | _ => fail E.unsupported
      let some i := st.fields.lookup u | fail E.unsupported
      -- the space of the norm is the field's: `\mathbb{R}^n`, or `\mathbb{T}^n` for a periodic
      -- field (its `L^\infty` norm over a period is its `L^\infty` norm on `ℝⁿ`; an `L^2`
      -- norm over a period is not read yet)
      let onTorus : Option Bool := match space with
        | .mul _ (.sup (.id d) _) => if d == w!"\\mathbb{T}" then some true else if d == w!"\\mathbb{R}" then some false else none
        | .mul _ (.id d) => if d == w!"\\mathbb{T}" then some true else if d == w!"\\mathbb{R}" then some false else none
        | _ => none
      if onTorus.any (· != i.periodic) || (i.periodic && isL2) then fail E.unsupported
      let rest ← targs.mapM fun a => do asReal (← term f sc pf a)
      let s := i.coords - rest.length
      if s != i.space && rest.length != 0 then fail E.unsupported
      let (F, _, _) ← head f sc (.id u)
      let comps := if 1 < i.dim then (List.range i.dim).map fun c => Tm.app F (.num (c + 1)) else [F]
      let pt := ((List.range s).map fun j => Tm.loc (s - 1 - j)) ++ rest.map (shift s 0)
      let sq := sumAll (comps.map fun c => let v := applyN (shift s 0 c) pt; Tm.mul v v)
      let mag := (List.range s).foldl (fun acc _ => Tm.lam .real .tt acc)
        (.app (.app (.prim .rpow) sq) (.div (.num 1) (.num 2)))
      -- the norm, a description: undefined when infinite
      pure (.the .real (.app (.app (.prim (if isL2 then .l2NormN s else .supNormN s)) (shift 1 0 mag)) (.loc 0)), .real)
  /-- `\partial^I f(x,y)`: the partial derivative of a multi-index `I` (its components
  `I_1`, … bound as variables) of a function of several variables, at a point or as a
  function; `none` for any other product. -/
  multiPartial : Nat → Scope → PF → MT → MT → M (Option (Tm × Ty))
    | 0, _, _, _, _ => pure none
    | f + 1, sc, pf, x, y => do
      let some mi := (match x with
          | .sup (.id d) (.id mi) => if d == w!"\\partial" then some mi else none
          | _ => none) | pure none
      let comps := ((List.range 8).map fun k => mi ++ [95] ++ (Nat.toDigits 10 (k + 1)).map Char.toNat).takeWhile
        fun nm => (lookupLocal sc nm).isSome
      let n := comps.length
      if n < 1 then fail E.undefined mi
      let (hd, args) := match y with
        | .app h as => (h, as)
        | _ => (y, [])
      let (F, fty, _) ← head f sc hd
      if realArity fty != some n then fail E.type
      let G := Tm.the (Ty.fns (n + n)) (.app (.app (.prim (.partialMulti n)) (shift 1 0 F)) (.loc 0))
      let idx ← comps.mapM fun nm => do asReal (← term f sc none (.id nm))
      if args.isEmpty then
        -- as a function of the point
        pure (some ((List.range n).foldl (fun acc _ => Tm.lam .real .tt acc)
          (applyN (shift n 0 G) (idx.map (shift n 0) ++ (List.range n).map fun j => Tm.loc (n - 1 - j))), Ty.fns n))
      else do
        if args.length != n then fail E.type
        let xs ← args.mapM fun a => do asReal (← term f sc pf a)
        pure (some (applyN G (idx ++ xs), .real))
  /-- A subscripted symbol `b_i` (the formula `m`). -/
  subTm : Nat → Scope → PF → MT → MT → MT → M (Tm × Ty)
    | 0, _, _, _, _, _ => fail E.unsupported
    | f + 1, sc, pf, m, b, i => do
      -- a bound variable with a subscript in its name (`C_m` of `there is $C_m>0$`)
      match (symKey m).bind (lookupLocal sc ·) with
      | some (j, t) => pure (.loc j, t)
      | none =>
      match b with
      | .id key => do
        -- (a finite field is not a set of real numbers)
        if key == w!"\\mathbb{F}" then fail E.finding finiteField
        -- `a_n` for an infinite sequence `a` (`Let $(a_n)$ be a sequence of real numbers`): its
        -- term at the natural number `n`; `(a_n)` with an index bound nowhere is the sequence
        -- (the sequence, also where a number of the same letter is bound: `a_n\to a`)
        let isFn (t : Ty) : Bool := match t with | .fn .real _ => true | _ => false
        if let some (j, sty) := lookupLocalTy isFn sc key <|> lookupLocal sc key then
          let st ← get
          if st.infSeqs.any (fun (e, k) => k == key && (e == st.curEnv || st.curProved == some e)) then
            if let .fn .real et := sty then
              let unbound ← match i with
                | .id n => pure ((lookupLocal sc n).isNone && (← lookupGlob n).isNone)
                | _ => pure false
              if unbound then return (.loc j, sty)
              let a ← asReal (← term f sc none i)
              let first := st.firstIndex key
              let exists_ : Tm := if first == 0 then .app (.prim .isNat) a else .and (.app (.prim .isNat) a) (.le (.num first) a)
              return (.guard exists_ (.app (.loc j) a), et)
        -- `a_k` for a family `a` that the result binds for the indices of a set (`For every
        -- integer $n$ let $a_n$ be …`): its member at `k`, defined where `k` is an index;
        -- `(a_n)` with an index bound nowhere is the family
        -- (the indices are numbers, or the elements of a type or of a set of them: `For every
        -- $v\in V$ let $a_v$ be …`)
        let anyFn (t : Ty) : Bool := match t with | .fn _ _ => true | _ => false
        if let some (j, .fn it et) := lookupLocalTy anyFn sc key <|> lookupLocal sc key then
          let stF ← get
          if let some (_, _, n, conds) := stF.families.find? (fun (e, k, _, _) => k == key && (e == stF.curEnv || stF.curProved == some e)) then
            let unbound ← match i with
              | .id v => pure ((lookupLocal sc v).isNone && (← lookupGlob v).isNone)
              | _ => pure false
            if unbound then return (.loc j, .fn it et)
            let (ti, tty) ← term f sc none i
            let a ← coerce ti tty it
            let ps ← conds.mapM fun φ => propOf f ((n, it) :: sc) none φ
            let cond := conjAll ((ps.map (Tm.subst a 0)).filter (· != .tt))
            return (if cond == .tt then .app (.loc j) a else .guard cond (.app (.loc j) a), et)
        -- `\mathrm{id}_X` of an object of a type with identities (the constant of the role
        -- `identity`: the identity morphism of an object of a category)
        if key == w!"id" || key == w!"\\mathrm{id}" || key == w!"\\operatorname{id}" || key == w!"\\mathrm{Id}" then
          let V := (← get).vocab
          if let some c := V.role? w!"identity" then
            let stI ← get
            match ← tryCatch (some <$> term f sc none i) (fun _ => do set stI; pure none) with
            | some (ti, tty) =>
              if let .fn a r := ((V.const? c).getD .prop).instPars [tty] then
                if a == tty && !r.hasPar then return (.app (.constAt c [tty]) ti, r)
              set stI
            | none => pure ()
        -- `\alpha_X` of a natural transformation and an object, `F_X` of a functor: the application of
        -- a sort of the categories of the article (one that names a constructor with a composition,
        -- `builtComposition`, or a category of functors and its morphisms, `hasComponents`) to an
        -- argument of the type of one of its applications
        if let some (j, t) := lookupLocal sc key then
          if ← hasComponents t then
            let calls ← methodsOf t .call
            if !calls.isEmpty then
              let stI ← get
              match ← tryCatch (some <$> term f sc none i) (fun _ => do set stI; pure none) with
              | some (ti, tty) =>
                match calls.find? (fun (_, cty) => match cty with | .fn _ (.fn a' _) => a' == tty | _ => false) with
                | some (c, cty) => return (Tm.app (.app c (.loc j)) ti, resultTy 2 cty)
                | none => set stI
              | none => pure ()
        -- `A_i` for a family `A` of the scope indexed by the elements of a type of the article
        -- (`Let $(A_i)_{i\in I}$ be a family of subsets of $X$`, `Let $A\colon I\to X$ be a
        -- map`): its member at the index `i`
        let beside ← besideFamily key
        if let some (j, .fn it et) := lookupLocal sc key then
          if it != .real && !beside then
            let stI ← get
            match ← tryCatch (some <$> term f sc none i) (fun _ => do set stI; pure none) with
            | some (ti, tty) => if tty == it then return (.app (.loc j) ti, et) else set stI
            | none => pure ()
        -- `x_i` for a sequence `x` of the scope (`x_1,\ldots,x_n`): its term, defined for
        -- the integers `i` from the first index to the last
        if let some (j, .fn .real et) := lookupLocal sc key then
          if et == .real || isBase et then
          if let some (_, lo, hi) := (← get).seqs.find? (·.1 == key) then
            let a ← asReal (← term f sc none i)
            let l ← asReal (← term f sc none lo)
            let h ← asReal (← term f sc none hi)
            return (.guard (conjAll [.app (.prim .isInt) a, .le l a, .le a h]) (.app (.loc j) a), et)
        -- `U_i` for a sequence of points of a vocabulary's type (a sample, `\mathbb{E}_C[\ldots]`):
        -- its term at the natural number `i`
        if let some (j, .fn .real (.base bt)) := (if beside then none else lookupLocal sc key) then
          let a ← asReal (← term f sc none i)
          return (.guard (.app (.prim .isNat) a) (.app (.loc j) a), .base bt)
        -- a constant with a subscript (`d_0`), unless the index is a variable
        let ck ← subConstKey sc m i
        let c ← match ck with
          | some k => lookupGlob k
          | none => pure none
        match c with
        | some (h, g) =>
          if g.family then fail E.unsupported key
          else do
            let (hd, hty, hdoms) ← withImplicit sc h g
            match pf, hty with
            | some (s, sty), .fn a _ =>
              if a == sty then applyAll hd hty hdoms [(s, sty)] else pure (hd, hty)
            | _, _ => pure (hd, hty)
        | none =>
        -- `M_i` for a type `M` of the article that is fibred over the type of the index `i`
        -- (`Let $(M_i)_{i\in I}$ be a family of additive commutative monoids`): the set of the
        -- elements of `M` over `i`, by the notion `the fibre of … over …` that the vocabulary
        -- has at the two types (read only where the symbol had no meaning)
        if let some (_, .kind k) := lookupLocal sc key then
          if (← lookupFam key).isNone then
            let stI ← get
            match ← tryCatch (some <$> term f sc none i) (fun _ => do set stI; pure none) with
            | some (ti, tty) =>
              let sty : Ty := .fn (.tvar k) .prop
              let ph : Phrase := [.w w!"fibre", .w w!"of", .v, .w w!"over", .v]
              match stI.vocab.notions.find? (fun n => n.name == ph && n.ty == .fn sty (.fn tty sty)) with
              | some n => return (.app (.app n.value (.lam (.tvar k) .tt .tt)) ti, sty)
              | none => set stI
            | none => pure ()
        let sign := match i with | .id [c] => c == 43 || c == 45 || c == 42 | _ => false
        if sign then fail E.undefined ((symKey m).getD key)
        -- (`x_0` is what is not defined, not `x`)
        let (h, g) ← liftO (← lookupFam key) E.undefined (match i with | .num _ => (symKey m).getD key | _ => key)
        if !g.family then fail E.unsupported key
        let as ← match i with
          | .tuple xs => if g.indices == xs.length then xs.mapM (term f sc none) else fail E.unsupported key
          | _ => do pure [← term f sc none i]
        let (h0, ty0, doms0) ← withImplicit sc h g
        applyAll h0 ty0 doms0 as
      | _ =>
        -- `(1/n)_{n\ge1}`, `(2^{-k})_{k\in\mathbb{N}}`: a sequence written by its terms with the
        -- range of its index, from a first natural number `c` on. Its term at the natural number
        -- `j` is the formula at `n=j+c` (`1, 1/2, 1/3, …`), and `0` at the numbers that are no
        -- natural numbers, as the article's sequences. Not with terms of a sequence of the
        -- article in it (`(a_n^2)_{n\ge1}`), whose index is the index of `a`.
        let range : Option (Codes × Nat) := match i with
          | .chain (.id v) [(.ge, .num c)] => some (v, c)
          | .chain (.id v) [(.gt, .num c)] => some (v, c + 1)
          | .chain (.id v) [(.mem, .id n)] => if n == w!"\\mathbb{N}" || n == w!"\\mathbb{N}_0" then some (v, 0) else none
          | _ => none
        -- (`\sup a_n` of a sequence)
        if let (.bound isSup (.id a), .id n) := (b, i) then
          fail E.finding (w!"write the index below the sign: $\\" ++ (if isSup then w!"sup" else w!"inf") ++ w!"_{" ++ n ++ w!"\\ge1}" ++ a ++ w!"_" ++ n ++ w!"$")
        let unnamed := w!"a subscript on a formula, such as $(B_k)_L$: name the quantity (Set $C_k\\coloneqq …$) and subscript the name"
        let some (v, c) := range | fail E.finding unnamed
        let st ← get
        let isSeq (k : Codes) : Bool := (lookupLocal sc k).isSome &&
          st.infSeqs.any fun (e, n) => n == k && (e == st.curEnv || st.curProved == some e)
        if !Grammar.isIndexNamed v || seqTermIndex isSeq 40 b != some none then
          fail E.finding unnamed
        if (lookupLocal sc v).isSome then fail E.shadow v
        let bt ← asReal (← term f ((v, .real) :: sc) none b)
        let at_ : Tm := if c == 0 then bt else .app (.lam .real .tt (shift 1 1 bt)) (.add (.loc 0) (.num c))
        return (.lam .real .tt (.cases (.app (.prim .isNat) (.loc 0)) at_ (.num 0)), .fn .real .real)
  propOf : Nat → Scope → PF → MT → M Tm
    | 0, _, _, _ => fail E.unsupported
    | g + 1, sc, pf, x => do
      let (p, t) ← term g sc pf x
      if t == .prop then pure p else fail E.type
  /-- What the domains of the functions of the text say of the letter `v`, `loc 0`, near the number `a`: `0\le x\land x\le1` for `f(x)`, and `0\le c+h\land c+h\le1` for
  `f(c+h)`, with `f\colon[0,1]\to\mathbb{R}` (`signedPoints`), as far as they do not hold anyhow. -/
  nearDomain : Nat → Scope → Codes → Tm → MT → M (List Tm)
    | 0, _, _, _, _ => pure []
    | g + 1, sc, v, a, body => do
      let ps ← signedPoints sc v body
      let cs ← withLetters sc (ps.flatMap fun (_, d) => openNames 64 [] d) do
        ps.mapM fun (x, d) => do
          let t ← term g sc none x
          member g sc t d
      pure (((cs.flatMap Tm.conjuncts).filter fun c => c != .tt && !nearHolds a c).eraseDups)
  /-- The set within which the derivative of the function `b` is taken, where the text gives `b` on a set with an end point: one-sided there. On an open set it is the
  derivative on the line. -/
  derivDomain : Nat → Scope → MT → M (Option Tm)
    | 0, _, _ => pure none
    | g + 1, sc, b => do
      let st ← get
      let isOpen (d : MT) : Bool := match d with
        | .ival _ _ lopen ropen => lopen && ropen
        | .tuple [_, _] => true
        -- (`Let $I$ be an open interval …`: what the text says of the letter, unless the sentence binds it again)
        | .id s => (sc.filter (·.1 == s)).length ≤ 1 && (st.envBinders.reverse.find? (·.name == s)).any fun b => match b.pred with
          | some (.lam _ _ p) =>
            let opens : List Tm := .prim (.setProp .isOpen) :: ((st.vocab.mods.filter fun (m : Modifier) => phraseWords m.phrase == [w!"open"] && m.ty == b.ty).map (·.pred))
            (Tm.conjuncts p).any fun c => match c with | .app h (.loc 0) => opens.contains h | _ => false
          | _ => false
        | _ => false
      let doms := st.sigDoms.filter fun (e, h, d, _) => (e == st.curEnv || st.curProved == some e) && (openNames 64 [] b).contains h && (lookupLocal sc h).isSome && !isOpen d
      let ds ← withLetters sc (doms.flatMap fun (_, _, d, _) => openNames 64 [] d) do
        tryCatch (fnDomains (member g) ((w!"@t", .real) :: sc) .real 4096 [b] []) fun _ => do
          set st
          pure []
      let ds := (ds.filter isSmaller).eraseDups
      pure (if ds.isEmpty || ds.all isOpenCond then none else some (.lam .real .tt (conjAll ds)))
  member : Nat → Scope → Tm × Ty → MT → M Tm
    | 0, _, _, _ => fail E.unsupported
    | g + 1, sc, x, dom => do
      -- an element of a type that the article binds, in an interval of the type's order
      let ofOrder : Bool := match x.2, dom with
        | .tvar _, .interval .. | .tvar _, .ival .. | .tvar _, .tuple [_, _] => true
        | _, _ => false
      if ofOrder then
        let (lo, hi, lopen, ropen) := match dom with
          | .interval a b => (a, b, false, false)
          | .ival a b lo ro => (a, b, lo, ro)
          | .tuple [a, b] => (a, b, true, true)
          | _ => (dom, dom, false, false)
        let end_ (upper : Bool) (e : MT) : M (Option Tm) := do
          if isInfty upper e then pure none else
          let t ← term g sc none e
          if t.2 != x.2 then fail E.type
          pure (some t.1)
        let l ← end_ false lo
        let h ← end_ true hi
        if (l.isNone && !lopen) || (h.isNone && !ropen) then fail E.unsupported
        match ← orderInterval x.2 l h lopen ropen with
        | some (s, _) => pure (.app s x.1)
        | none => fail E.finding (w!"an interval of " ++ (← tyName x.2) ++ w!" has no meaning: " ++ (← tyName x.2) ++
            w!" was bound without an order (a partially ordered set has one)")
      else
      match dom with
      | .interval lo hi => do
        -- (an element of the interval type that the domain is: nothing to say)
        if ((← intervalType dom).map (·.ty)) == some x.2 then pure .tt
        else
          let l ← asReal (← term g sc none lo)
          let h ← asReal (← term g sc none hi)
          pure (interval l h (← asReal x))
      | .ival lo hi lopen ropen => do
        let l ← if isInfty false lo then (if lopen then pure none else fail E.unsupported)
          else do let t ← term g sc none lo; pure (some (← asReal t))
        let h ← if isInfty true hi then (if ropen then pure none else fail E.unsupported)
          else do let t ← term g sc none hi; pure (some (← asReal t))
        pure (rayTm l h lopen ropen (← asReal x))
      | .tuple [lo, hi] => do
        -- `x ∈ (a,b)`: an open interval, `x ∈ (0,\infty)` a ray
        let l ← if isInfty false lo then pure none
          else do let t ← term g sc none lo; pure (some (← asReal t))
        let h ← if isInfty true hi then pure none
          else do let t ← term g sc none hi; pure (some (← asReal t))
        pure (rayTm l h true true (← asReal x))
      | .id n => do
        if n == w!"\\mathbb{R}" then do let _ ← asReal x; pure .tt else
        -- (a set that a sentence binds: `Let $S$ be a compact set`, then `$x\in S$`)
        if let some (i, .fn a .prop) := lookupLocal sc n then
          -- (`0\in K` for `K\subseteq\mathbb{R}^n`: the zero vector)
          if let (.num 0, .real, some d) := (x.1, x.2, (originOf (← get) n).bind (·.inside)) then
            if let some (z :: _) ← zeroIn (term g sc none) d (.fn a .prop) then
              if a != .real then return ← memberOf (.loc i) z a
          return ← memberOf (.loc i) x a
        -- (an element of an object that is no set, `v\in e` for an edge `e`)
        if let some (i, t) := lookupLocal sc n then
          if let some p ← elementOf (.loc i) t x then return p
        -- (an element of the domain of a set of sets: the set that it is)
        match ← domainSet sc n with
        | some (p, a) => return ← memberOf p x a
        | none => pure ()
        -- (a type that the article binds, `$1\in R$`, `$gh\in G$`: an element of the type is
        -- in it, and that is all the formula says)
        if let some (_, .kind k) := lookupLocal sc n then
          let _ ← memberOf (.lam (.tvar k) .tt .tt) x (.tvar k)
          return .tt
        match ← lookupGlob n, builtinConst n with
        | none, some (p, .fn a .prop) => do standardMeaning n; let x' ← coerce x.1 x.2 a; pure (.app p x')
        | _, _ =>
        let (i, gl) ← liftO (← lookupGlob n) E.undefined n
        -- (a set defined among the variables of a result, `Let $A=\{a,b\}$`: the set of the
        -- variables of this context)
        let (p, pty, _) ← withImplicit sc i gl
        match pty with
        | .fn a .prop => memberOf p x a
        | _ => fail E.type
      | _ => do
        -- any other set of real numbers: `\{x\in A : …\}`, `A\cup B`, …
        let (p, t) ← term g sc none dom
        match t with
        | .fn a .prop => memberOf p x a
        | _ => match ← elementOf p t x with
          | some p => pure p
          | none => fail E.type
  setOf : Nat → Scope → MT → MT → List MT → M (Tm × Ty)
    | 0, _, _, _, _ => fail E.unsupported
    | g + 1, sc, pat, dom, conds =>
      match pat, dom with
      | .id v, d => do
        -- (no stated domain: the real numbers)
        if Math.isUnstatedReals d then noteUnsaid [v]
        let d := if Math.isUnstatedReals d then .id w!"\\mathbb{R}" else d
        let st0 ← get
        let (ty, pred) ← tryCatch (elemDom g d) fun e => do
          set st0
          -- (a set of the scope, not of numbers: `1\neq g\in G` for a group `G`)
          let (p, t) ← tryCatch (term g sc none d) fun _ => do set st0; throw e
          match t with
          | .fn a .prop => pure (a, some (.app (shift 1 0 p) (.loc 0)))
          | _ => do set st0; throw e
        let sc' := (v, ty) :: sc
        let cs ← conds.mapM fun c => do
          let (p, t) ← term g sc' none c
          if t == .prop then pure p else fail E.type
        let mem := match pred with | some p => [p] | none => []
        -- (a letter the article declares to be an integer)
        let st ← get
        let mem := match (if ty == .real then declaredInt st v (.loc 0) else .tt) with
          | .tt => mem
          | i => i :: mem
        pure (.lam ty .tt (conjAll (mem ++ cs)), .fn ty .prop)
      | .tuple [.id v1, .id v2], .sup d (.num 2) => do
        let (ty, pred) ← elemDom g d
        let sc' := (v2, ty) :: (v1, ty) :: sc
        let cs ← conds.mapM fun c => do
          let (p, t) ← term g sc' none c
          if t == .prop then pure p else fail E.type
        -- both coordinates lie in the domain; `p` speaks about `loc 0`
        let mem := match pred with
          | some p => [Tm.and (.app (.lam ty .tt p) (.loc 1)) (.app (.lam ty .tt p) (.loc 0))]
          | none => []
        pure (.lam ty .tt (.lam ty .tt (conjAll (mem ++ cs))), .fn ty (.fn ty .prop))
      | _, _ => fail E.unsupported
  /-- Element type of an interval domain, and the membership predicate of the
  innermost bound variable (`loc 0`). -/
  elemDom : Nat → MT → M (Ty × Option Tm)
    | 0, _ => fail E.unsupported
    | g + 1, d => do
      if let some iv ← intervalType d then return (iv.ty, none)
      match d with
        | .interval (.neg (.num a)) (.num b) => pure (.real, some (interval (.neg (.num a)) (.num b) (.loc 0)))
        | .interval (.num a) (.num b) => pure (.real, some (interval (.num a) (.num b) (.loc 0)))
        | .ival a b lo ro => do
          let a' ← constEnd false lo a
          let b' ← constEnd true ro b
          pure (.real, some (rayTm a' b' lo ro (.loc 0)))
        | .tuple [a, b] => do
          let a' ← constEnd false true a
          let b' ← constEnd true true b
          pure (.real, some (rayTm a' b' true true (.loc 0)))
        | .id n =>
          standardMeaning n
          if n == w!"\\mathbb{R}" then pure (.real, none)
          else match builtinConst n with
            | some (.lam .real .tt p, .fn .real .prop) => pure (.real, some p)
            | _ => fail E.finding (w!"the elements of a set $\\{x\\in A : …\\}$ are taken from a set of numbers; " ++ n ++ w!" is not one Leanify knows")
        | _ => do
          -- any other closed set of real numbers (`\mathbb{R}\setminus\{0\}`)
          let (p, t) ← term g [] none d
          if t == .fn .real .prop then pure (.real, some (.app (shift 1 0 p) (.loc 0))) else fail E.unsupported

/-- A notation with several meanings as the one that its arguments pick (`pickAlt`), any other formula as it is. -/
def resolveAlt (sc : Scope) (m : MT) : M MT := match altsOf m with
  | some (own, std) => pickAlt (term 100000) sc own std
  | none => pure m

/-- Elaborate a lambda `pat ↦ body` with the given argument types and result type. -/
def lam (f : Nat) (sc : Scope) (pat : MT) (args : List Ty) (res : Option Ty) (body : MT) :
    M (Tm × Ty) := do
  let names ← match pat with
    | .id v => pure [v]
    | .tuple vs => vs.mapM fun v => match v with | .id n => pure n | _ => fail E.unsupported
    | _ => fail E.unsupported
  if names.length != args.length then fail E.type
  let sc' := (names.zip args).reverse ++ sc
  let (b, bty) ← term f sc' none body
  let (b, bty) ← match res with
    | some r => do pure (← coerce b bty r, r)
    | none => pure (b, bty)
  let rec wrap : List Ty → Tm × Ty
    | [] => (b, bty)
    | t :: ts => let (x, xt) := wrap ts; (.lam t .tt x, .fn t xt)
  pure (wrap args)

end Elab
end Leanify
