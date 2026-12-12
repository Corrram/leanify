import Lean

/-! # Typed core terms

Every symbol that an article introduces is a *global definition*: its value is
the denotation of the article's own defining formula. Two further sources of
meaning exist, both fixed before the article is read:

* the core prelude (`Prim`): real powers, `min`/`max`, derivatives, integrals over
  intervals, sums, limits and the standard functions, with their usual mathlib
  meaning;
* the vocabulary of the article (`Vocab`, `Model`): base types and constants
  supplied by a downstream library, each with a Lean meaning that is reviewed
  once and shared by every article that uses the vocabulary.

Partial operations are total (as in mathlib), but every compiled term also has a
syntactic *definedness condition* (`Tm.defined`). A compiled claim means
`defined ∧ claim`, so a formula such as `1/0 = 0` or a real power of a negative
number cannot become true for a conventional reason.

This module is purely syntactic and does not depend on mathlib: the compiler
(lexing, parsing and elaboration) only manipulates these terms. Their meaning is
given in `Leanify.Denote`. -/

namespace Leanify

inductive Ty where
  | real | prop
  | fn (a b : Ty)
  /-- The `k`-th base type declared by the vocabulary. -/
  | base (k : Nat)
  /-- The `n`-th type that the article binds (`Let $G$ be a group.`): the elements of `G`. -/
  | tvar (n : Nat)
  /-- The type of the variable that *is* such a type: `∀ G : kind n, …` is said of every type
  `tvar n`. The classes that the type has (`Group G`) are hypotheses about it (`Tm.inst`). -/
  | kind (n : Nat)
  /-- The `j`-th type parameter of an entry of the vocabulary that is written for every type
  (`xy` on a type with a multiplication): replaced by a type where the entry is used. -/
  | par (j : Nat)
  /-- The `c`-th class or type constructor of the vocabulary (`TopologicalSpace`). -/
  | tcon (c : Nat)
  /-- A class or type constructor at a type (`TopologicalSpace X`): the type of the structures
  of that class on the type. A variable of it is a structure that the article names
  (`Let $\tau$ be a topology on $X$`). -/
  | tapp (f a : Ty)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

infixr:60 " ⟶ " => Ty.fn

abbrev Ty.rfun : Ty := .real ⟶ .real

/-- Standard properties of a real function on a domain (`Leanify.Prelude`). -/
inductive FnProp where
  | convex | strictConvex | strictConcave | strictAnti | monotone | antitone
  | bounded | nonneg | pos | differentiable | contDiff | injective
  | lowerSemicont | upperSemicont | lipschitz
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Standard properties of a set of points of the plane. -/
inductive SetProp where
  | closed | isOpen | bounded | connected
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Standard functions of a real variable, with their mathlib meaning. `\log` and
`\tan` are applied only inside their domains (the compiler adds the condition). -/
inductive RealFn where
  | exp | log | sin | cos | tan
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The core prelude: standard notions of real analysis with their usual mathlib
meaning (`Leanify.Prelude`). -/
inductive Prim where
  | rpow | min | max
  /-- `hasDerivWithin f S x d`: `f` has derivative `d` at `x` within `S`. -/
  | hasDerivWithin
  /-- `intervalIntegral a b f`: the oriented integral `∫_a^b f`. -/
  | intervalIntegral
  /-- `intervalIntegrable f a b`: `f` is integrable between `a` and `b`. -/
  | intervalIntegrable
  /-- `integralOn S f`: the integral of `f` over the set `S` of real numbers (a ray or the
  line: `\int_{-\infty}^x`, `\int_a^\infty`, `\int_{-\infty}^\infty`). -/
  | integralOn
  /-- `integrableOn f S`: `f` is integrable over the set `S`. -/
  | integrableOn
  /-- `ae p`: `p` holds for almost every real number (for Lebesgue measure). The compiler
  applies it to the definedness condition of an integrand: an integral is meaningful if
  its integrand is defined almost everywhere and integrable, and it does not depend on
  what happens on a set of measure zero. -/
  | ae
  /-- Shapes of a set of points of the plane: compact, convex, symmetric about the origin. -/
  | compact2 | convex2 | symm2
  /-- Properties of a real function on a domain: continuous, concave, strictly increasing. -/
  | continuousOn | concaveOn | strictMonoOn
  /-- Further properties of a real function on a domain. -/
  | fnProp (k : FnProp)
  /-- Further properties of a set of points of the plane. -/
  | setProp (k : SetProp)
  /-- `\exp`, `\log`, `\sin`, `\cos`, `\tan`. -/
  | realFn (k : RealFn)
  /-- The number `π`. -/
  | pi
  /-- Integers and natural numbers (`0,1,2,…`) among the real numbers. -/
  | isInt | isNat
  /-- `\lfloor x\rfloor` and `\lceil x\rceil`, as real numbers. -/
  | floor | ceil
  /-- `finSum a b f`: `∑_{k=a}^{b} f(k)` over the integers between `a` and `b` (`finProd`: the product). -/
  | finSum | finProd
  /-- `sumOn S f`: `∑_{x∈S} f(x)` over the elements of a finite set `S` of real numbers
  (`prodOn`: the product). The compiler asks that `S` is finite: an infinite set has no sum. -/
  | sumOn | prodOn
  /-- `series a f`: `∑_{k=a}^{∞} f(k)`, the limit of the partial sums; `seriesConv a f`:
  the partial sums converge. -/
  | series | seriesConv
  /-- `limAt a D f`: `\lim_{x\to a} f(x)` for `x ∈ D`, `x ≠ a`; `limAtConv a D f`: it exists
  and `a` is a limit point of `D`. -/
  | limAt | limAtConv
  /-- `limTop D f`: `\lim_{x\to\infty} f(x)` for `x ∈ D`; `limTopConv D f`: it exists and `D`
  is unbounded above. A sequence `\lim_{n\to\infty} a_n` is the limit within the natural
  numbers. -/
  | limTop | limTopConv
  /-- `n!` and `\binom{n}{k}` for natural numbers. -/
  | factorial | binom
  /-- `zpow x k`: `x^k` for an integer `k`. -/
  | zpow
  /-- Functions of `n` real variables (curried, `Ty.fns n`) and sets of points of
  `ℝⁿ` (`Ty.setN n`): `smoothN n f S` (`C^∞` on `S`), `compactSuppIn n f S` (the
  support of `f` is compact and contained in `S`), `isCompactN n S`, `supportIn n f S`
  (the support of `f`, its closure, is contained in `S`). Norms and integrals over
  `ℝⁿ` are relations, used through a description (`the r with l2NormN n f r`), so
  that an infinite norm or a non-integrable function leaves the quantity undefined
  rather than giving it a junk value: `l2NormN n f r` (`‖f‖_{L²} = r`), `supNormN n f r`
  (`‖f‖_{L^∞} = r`), `integralN n f r` (`f` is integrable and `∫ f = r`). -/
  | smoothN (n : Nat) | compactSuppIn (n : Nat) | isCompactN (n : Nat) | supportIn (n : Nat)
  | l2NormN (n : Nat) | supNormN (n : Nat) | integralN (n : Nat)
  /-- `partialMulti n f g`: `f` (of `n` variables) is smooth, and `g` gives its partial
  derivatives of every order: `g(I₁,…,Iₙ,x₁,…,xₙ) = ∂^I f(x)` for a multi-index `I`
  (`0` where `I` is not one). `∂^I f` is the description of `g`. -/
  | partialMulti (n : Nat)
  /-- `cardIs P r`: the set of real numbers `P` is finite and has `r` elements. A number of
  elements is a description (`the r with cardIs P r`), so that an infinite set has none. -/
  | cardIs
  /-- `finiteN n S`: the set of points of `ℝⁿ` (`Ty.setN n`) is finite (the solutions of an
  equation in `n` unknowns). -/
  | finiteN (n : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Real functions of `n` real variables, curried. -/
def Ty.fns : Nat → Ty
  | 0 => .real
  | n + 1 => .real ⟶ Ty.fns n

/-- Sets of points of `ℝⁿ`, as curried predicates. -/
def Ty.setN : Nat → Ty
  | 0 => .prop
  | n + 1 => .real ⟶ Ty.setN n

def Prim.ty : Prim → Ty
  | .rpow | .min | .max => .real ⟶ .real ⟶ .real
  | .hasDerivWithin => Ty.rfun ⟶ (.real ⟶ .prop) ⟶ .real ⟶ .real ⟶ .prop
  | .intervalIntegral => .real ⟶ .real ⟶ Ty.rfun ⟶ .real
  | .intervalIntegrable => Ty.rfun ⟶ .real ⟶ .real ⟶ .prop
  | .integralOn => (.real ⟶ .prop) ⟶ Ty.rfun ⟶ .real
  | .integrableOn => Ty.rfun ⟶ (.real ⟶ .prop) ⟶ .prop
  | .ae => (.real ⟶ .prop) ⟶ .prop
  | .compact2 | .convex2 | .symm2 => (.real ⟶ .real ⟶ .prop) ⟶ .prop
  | .continuousOn | .concaveOn | .strictMonoOn | .fnProp _ => Ty.rfun ⟶ (.real ⟶ .prop) ⟶ .prop
  | .setProp _ => (.real ⟶ .real ⟶ .prop) ⟶ .prop
  | .realFn _ => .real ⟶ .real
  | .pi => .real
  | .isInt | .isNat => .real ⟶ .prop
  | .floor | .ceil => .real ⟶ .real
  | .finSum | .finProd => .real ⟶ .real ⟶ Ty.rfun ⟶ .real
  | .sumOn | .prodOn => (.real ⟶ .prop) ⟶ Ty.rfun ⟶ .real
  | .series => .real ⟶ Ty.rfun ⟶ .real
  | .seriesConv => .real ⟶ Ty.rfun ⟶ .prop
  | .limAt => .real ⟶ (.real ⟶ .prop) ⟶ Ty.rfun ⟶ .real
  | .limAtConv => .real ⟶ (.real ⟶ .prop) ⟶ Ty.rfun ⟶ .prop
  | .limTop => (.real ⟶ .prop) ⟶ Ty.rfun ⟶ .real
  | .limTopConv => (.real ⟶ .prop) ⟶ Ty.rfun ⟶ .prop
  | .factorial => .real ⟶ .real
  | .binom | .zpow => .real ⟶ .real ⟶ .real
  | .smoothN n | .compactSuppIn n | .supportIn n => Ty.fns n ⟶ Ty.setN n ⟶ .prop
  | .isCompactN n => Ty.setN n ⟶ .prop
  | .l2NormN n | .supNormN n | .integralN n => Ty.fns n ⟶ .real ⟶ .prop
  | .partialMulti n => Ty.fns n ⟶ Ty.fns (n + n) ⟶ .prop
  | .cardIs => (.real ⟶ .prop) ⟶ .real ⟶ .prop
  | .finiteN n => Ty.setN n ⟶ .prop

namespace Ty

/-- The type with its parameters replaced by `ts` (`par j` by the `j`-th of them). -/
def instPars (ts : List Ty) : Ty → Ty
  | .par j => ts.getD j (.par j)
  | .fn a b => .fn (instPars ts a) (instPars ts b)
  | .tapp f a => .tapp (instPars ts f) (instPars ts a)
  -- (in an entry written for every type, `kind j` is the kind of the parameter `par j`)
  | .kind j => match ts[j]? with
    | some (.tvar m) => .kind m
    | _ => .kind j
  | t => t

/-- Whether the type has a parameter. -/
def hasPar : Ty → Bool
  | .par _ => true
  | .fn a b => hasPar a || hasPar b
  | .tapp f a => hasPar f || hasPar a
  | _ => false

/-- Whether the type has the parameter `par j`. -/
def hasParAt (j : Nat) : Ty → Bool
  | .par i => i == j
  | .fn a b => hasParAt j a || hasParAt j b
  | .tapp f a => hasParAt j f || hasParAt j a
  | _ => false

/-- The parameters of the type, added to `acc` (each once): `t.hasParAt j` is
`(parsInto acc t).contains j` for `j` not in `acc`. -/
def parsInto : List Nat → Ty → List Nat
  | acc, .par j => if acc.contains j then acc else j :: acc
  | acc, .fn a b => parsInto (parsInto acc a) b
  | acc, .tapp f a => parsInto (parsInto acc f) a
  | acc, _ => acc

/-- The types that the parameters of `pat` are where `pat` is the type `t` (`par 0 ⟶ prop`
at `X ⟶ prop`: the parameter `0` is `X`), added to `acc`; `none` if it is not that type. -/
def parsAt : Ty → Ty → List (Nat × Ty) → Option (List (Nat × Ty))
  | .par j, t, acc => match acc.lookup j with
    | some u => if u == t then some acc else none
    | none => some (acc ++ [(j, t)])
  | .fn a b, .fn a' b', acc => (parsAt a a' acc).bind (parsAt b b')
  | .tapp f a, .tapp f' a', acc => (parsAt f f' acc).bind (parsAt a a')
  | p, t, acc => if p == t then some acc else none

/-- The types that the article binds among the parts of the type. -/
def tvars : Ty → List Nat
  | .tvar n | .kind n => [n]
  | .fn a b => tvars a ++ tvars b
  | .tapp f a => tvars f ++ tvars a
  | _ => []

/-- Whether the type is about a type that the article binds. -/
def bound (t : Ty) : Bool := !t.tvars.isEmpty

/-- The type with the types `n` that the article binds replaced as `σ` says (`tvar n` by
`σ n`, and `kind n` by the kind of the type that `σ n` is). -/
def substTvars (σ : List (Nat × Ty)) : Ty → Ty
  | .tvar n => (σ.lookup n).getD (.tvar n)
  | .kind n => match σ.lookup n with
    | some (.tvar m) => .kind m
    | _ => .kind n
  | .fn a b => .fn (substTvars σ a) (substTvars σ b)
  | .tapp f a => .tapp (substTvars σ f) (substTvars σ a)
  | t => t

/-- The types that the types `ns` of the pattern `p` are in the type `t`, added to `acc`:
`G → Prop` is `H → Prop` with `G` as `H`. `none` if `t` is not the pattern at types that the
article binds, or if a type of the pattern would be two types. A real number where the
pattern has one of its types says nothing (a numeral is an element of every type that has
it). -/
def matchTvars (ns : List Nat) : Ty → Ty → List (Nat × Ty) → Option (List (Nat × Ty))
  | .tvar n, t, acc =>
    if ns.contains n then
      match t with
      | .tvar m => match acc.lookup n with
        | some u => if u == .tvar m then some acc else none
        | none => some (acc ++ [(n, .tvar m)])
      | .real => some acc
      | _ => none
    else if t == .tvar n || t == .real then some acc else none
  | .fn a b, .fn a' b', acc => (matchTvars ns a a' acc).bind (matchTvars ns b b')
  | .tapp f a, .tapp f' a', acc => (matchTvars ns f f' acc).bind (matchTvars ns a a')
  | p, t, acc => if p == t then some acc else none

/-- The class or type constructor at the head of a type and its arguments
(`TopologicalSpace X`: the constructor and `[X]`). -/
def conApp : Ty → Option (Nat × List Ty)
  | .tcon c => some (c, [])
  | .tapp f a => match conApp f with
    | some (c, as) => some (c, as ++ [a])
    | none => none
  | _ => none

end Ty

/-- Untyped core terms with de Bruijn locals, indexed article definitions
(`glob`) and vocabulary constants (`const`). Types are checked by `typeOf`;
ill-typed terms have no denotation. -/
inductive Tm where
  | glob (i : Nat)
  | loc (i : Nat)
  | prim (p : Prim)
  | const (i : Nat)
  | app (f x : Tm)
  /-- `lam t dom body`: a function on `t`; `dom` (a proposition about the bound
  variable) is its declared domain, used only for definedness. -/
  | lam (t : Ty) (dom body : Tm)
  | num (n : Nat)
  | add (x y : Tm) | sub (x y : Tm) | mul (x y : Tm) | div (x y : Tm)
  | neg (x : Tm) | abs (x : Tm)
  | powNat (x : Tm) (n : Nat)
  /-- `cases c v rest`: the first branch whose condition holds. -/
  | cases (c v rest : Tm)
  | undef (t : Ty)
  | eq (x y : Tm) | lt (x y : Tm) | le (x y : Tm)
  | tt
  | not (p : Tm) | and (p q : Tm) | or (p q : Tm) | imp (p q : Tm) | iff (p q : Tm)
  | all (t : Ty) (body : Tm) | ex (t : Ty) (body : Tm)
  /-- Semantically transparent; contributes the condition to definedness. -/
  | guard (c e : Tm)
  /-- The definite description `the x : t such that body`. It is defined only
  when exactly one such `x` exists. -/
  | the (t : Ty) (body : Tm)
  /-- A constant of the vocabulary that is written for every type, at the types `tys`
  (`x y` in a group `G`: the multiplication at `G`). Its type is the constant's with the
  parameters replaced. The classes it needs are found where it is stated in Lean. -/
  | constAt (i : Nat) (tys : List Ty)
  /-- A structure of the class `c` is there (`Group G`). As the hypothesis of an implication
  (`∀ G, inst (Group G) → …`) it is the structure that the conclusion is about: every
  group structure on `G`. -/
  | inst (c : Ty)
  /-- The numeral `n` as an element of the type `t` that the article binds (`1` in a group,
  `0` and `2` in a ring: Lean's `(n : t)`). -/
  | numAt (n : Nat) (t : Ty)
  /-- The definition `glob i` of the article at other types than those it was made with: a
  definition about types that the article binds (`central`, of the elements of a group `G`)
  is one of every such type, and `σ` says which type is in the place of each of its own
  (`G` is `H`). In Lean it is the same definition, which takes its types as arguments. -/
  | globAt (i : Nat) (σ : List (Nat × Ty))
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The type of a term, given the types of vocabulary constants (`cs`), article
definitions (`gs`) and locals (`ls`). -/
def typeOf (cs gs : List Ty) (ls : List Ty) : Tm → Option Ty
  | .glob i => gs[i]?
  | .loc i => ls[i]?
  | .prim p => some p.ty
  | .const i => cs[i]?
  | .app f x =>
    match typeOf cs gs ls f, typeOf cs gs ls x with
    | some (.fn a b), some a' => if a' = a then some b else none
    | _, _ => none
  | .lam t _ body =>
    match typeOf cs gs (t :: ls) body with
    | some b => some (.fn t b)
    | none => none
  | .num _ => some .real
  | .add x y | .sub x y | .mul x y | .div x y =>
    match typeOf cs gs ls x, typeOf cs gs ls y with
    | some .real, some .real => some .real
    | _, _ => none
  | .neg x | .abs x =>
    match typeOf cs gs ls x with
    | some .real => some .real
    | _ => none
  -- (a power with a numeral as exponent: of a real number, or of an element of a type that
  -- the article binds, `g^2` in a monoid)
  | .powNat x _ =>
    match typeOf cs gs ls x with
    | some .real => some .real
    | some (.tvar k) => some (.tvar k)
    | _ => none
  | .cases _ v _ => typeOf cs gs ls v
  | .undef t => some t
  | .eq _ _ | .lt _ _ | .le _ _ | .tt | .not _ | .and _ _ | .or _ _ | .imp _ _ | .iff _ _
  | .all _ _ | .ex _ _ => some .prop
  | .guard _ e => typeOf cs gs ls e
  | .the t _ => some t
  | .constAt i tys => (cs[i]?).map (Ty.instPars tys)
  | .inst _ => some .prop
  | .numAt _ t => some t
  | .globAt i σ => (gs[i]?).map (Ty.substTvars σ)

namespace Tm

/-- Shift free local indices `≥ c` by `k` (for moving terms under binders). -/
def shift (k : Nat) : Nat → Tm → Tm
  | c, .loc i => if i < c then .loc i else .loc (i + k)
  | c, .app f x => .app (shift k c f) (shift k c x)
  | c, .lam t d b => .lam t (shift k (c + 1) d) (shift k (c + 1) b)
  | c, .add x y => .add (shift k c x) (shift k c y)
  | c, .sub x y => .sub (shift k c x) (shift k c y)
  | c, .mul x y => .mul (shift k c x) (shift k c y)
  | c, .div x y => .div (shift k c x) (shift k c y)
  | c, .neg x => .neg (shift k c x)
  | c, .abs x => .abs (shift k c x)
  | c, .powNat x n => .powNat (shift k c x) n
  | c, .cases p v r => .cases (shift k c p) (shift k c v) (shift k c r)
  | c, .eq x y => .eq (shift k c x) (shift k c y)
  | c, .lt x y => .lt (shift k c x) (shift k c y)
  | c, .le x y => .le (shift k c x) (shift k c y)
  | c, .not p => .not (shift k c p)
  | c, .and p q => .and (shift k c p) (shift k c q)
  | c, .or p q => .or (shift k c p) (shift k c q)
  | c, .imp p q => .imp (shift k c p) (shift k c q)
  | c, .iff p q => .iff (shift k c p) (shift k c q)
  | c, .all t b => .all t (shift k (c + 1) b)
  | c, .ex t b => .ex t (shift k (c + 1) b)
  | c, .guard p e => .guard (shift k c p) (shift k c e)
  | c, .the t b => .the t (shift k (c + 1) b)
  | _, t => t

/-- Replace the local `loc j` (at binder depth `j` of the term) by `s`, lowering
the locals above it (the substitution of β-reduction; `s` is closed under the
binders it is moved under by `shift`). -/
def subst (s : Tm) : Nat → Tm → Tm
  | j, .loc i => if i < j then .loc i else if i == j then shift j 0 s else .loc (i - 1)
  | j, .app f x => .app (subst s j f) (subst s j x)
  | j, .lam t d b => .lam t (subst s (j + 1) d) (subst s (j + 1) b)
  | j, .add x y => .add (subst s j x) (subst s j y)
  | j, .sub x y => .sub (subst s j x) (subst s j y)
  | j, .mul x y => .mul (subst s j x) (subst s j y)
  | j, .div x y => .div (subst s j x) (subst s j y)
  | j, .neg x => .neg (subst s j x)
  | j, .abs x => .abs (subst s j x)
  | j, .powNat x n => .powNat (subst s j x) n
  | j, .cases p v r => .cases (subst s j p) (subst s j v) (subst s j r)
  | j, .eq x y => .eq (subst s j x) (subst s j y)
  | j, .lt x y => .lt (subst s j x) (subst s j y)
  | j, .le x y => .le (subst s j x) (subst s j y)
  | j, .not p => .not (subst s j p)
  | j, .and p q => .and (subst s j p) (subst s j q)
  | j, .or p q => .or (subst s j p) (subst s j q)
  | j, .imp p q => .imp (subst s j p) (subst s j q)
  | j, .iff p q => .iff (subst s j p) (subst s j q)
  | j, .all t b => .all t (subst s (j + 1) b)
  | j, .ex t b => .ex t (subst s (j + 1) b)
  | j, .guard p e => .guard (subst s j p) (subst s j e)
  | j, .the t b => .the t (subst s (j + 1) b)
  | _, t => t

/-- Replace the article definition `glob i` by the local that is `loc j` outside the
binders of the term (the right-hand side of a recursive definition, as a condition on
the function that it defines). -/
def abstractGlob (i : Nat) : Nat → Tm → Tm
  | j, .glob k => if k == i then .loc j else .glob k
  | j, .app f x => .app (abstractGlob i j f) (abstractGlob i j x)
  | j, .lam t d b => .lam t (abstractGlob i (j + 1) d) (abstractGlob i (j + 1) b)
  | j, .add x y => .add (abstractGlob i j x) (abstractGlob i j y)
  | j, .sub x y => .sub (abstractGlob i j x) (abstractGlob i j y)
  | j, .mul x y => .mul (abstractGlob i j x) (abstractGlob i j y)
  | j, .div x y => .div (abstractGlob i j x) (abstractGlob i j y)
  | j, .neg x => .neg (abstractGlob i j x)
  | j, .abs x => .abs (abstractGlob i j x)
  | j, .powNat x n => .powNat (abstractGlob i j x) n
  | j, .cases p v r => .cases (abstractGlob i j p) (abstractGlob i j v) (abstractGlob i j r)
  | j, .eq x y => .eq (abstractGlob i j x) (abstractGlob i j y)
  | j, .lt x y => .lt (abstractGlob i j x) (abstractGlob i j y)
  | j, .le x y => .le (abstractGlob i j x) (abstractGlob i j y)
  | j, .not p => .not (abstractGlob i j p)
  | j, .and p q => .and (abstractGlob i j p) (abstractGlob i j q)
  | j, .or p q => .or (abstractGlob i j p) (abstractGlob i j q)
  | j, .imp p q => .imp (abstractGlob i j p) (abstractGlob i j q)
  | j, .iff p q => .iff (abstractGlob i j p) (abstractGlob i j q)
  | j, .all t b => .all t (abstractGlob i (j + 1) b)
  | j, .ex t b => .ex t (abstractGlob i (j + 1) b)
  | j, .guard p e => .guard (abstractGlob i j p) (abstractGlob i j e)
  | j, .the t b => .the t (abstractGlob i (j + 1) b)
  | _, t => t

/-- Shift vocabulary constant indices by `k` (for appending vocabularies). -/
def shiftConst (k : Nat) : Tm → Tm
  | .const i => .const (i + k)
  | .constAt i tys => .constAt (i + k) tys
  | .app f x => .app (shiftConst k f) (shiftConst k x)
  | .lam t d b => .lam t (shiftConst k d) (shiftConst k b)
  | .add x y => .add (shiftConst k x) (shiftConst k y)
  | .sub x y => .sub (shiftConst k x) (shiftConst k y)
  | .mul x y => .mul (shiftConst k x) (shiftConst k y)
  | .div x y => .div (shiftConst k x) (shiftConst k y)
  | .neg x => .neg (shiftConst k x)
  | .abs x => .abs (shiftConst k x)
  | .powNat x n => .powNat (shiftConst k x) n
  | .cases p v r => .cases (shiftConst k p) (shiftConst k v) (shiftConst k r)
  | .eq x y => .eq (shiftConst k x) (shiftConst k y)
  | .lt x y => .lt (shiftConst k x) (shiftConst k y)
  | .le x y => .le (shiftConst k x) (shiftConst k y)
  | .not p => .not (shiftConst k p)
  | .and p q => .and (shiftConst k p) (shiftConst k q)
  | .or p q => .or (shiftConst k p) (shiftConst k q)
  | .imp p q => .imp (shiftConst k p) (shiftConst k q)
  | .iff p q => .iff (shiftConst k p) (shiftConst k q)
  | .all t b => .all t (shiftConst k b)
  | .ex t b => .ex t (shiftConst k b)
  | .guard p e => .guard (shiftConst k p) (shiftConst k e)
  | .the t b => .the t (shiftConst k b)
  | t => t

/-- Renumber vocabulary constant indices by `f`. -/
def mapConst (f : Nat → Nat) : Tm → Tm
  | .const i => .const (f i)
  | .constAt i tys => .constAt (f i) tys
  | .app g x => .app (mapConst f g) (mapConst f x)
  | .lam t d b => .lam t (mapConst f d) (mapConst f b)
  | .add x y => .add (mapConst f x) (mapConst f y)
  | .sub x y => .sub (mapConst f x) (mapConst f y)
  | .mul x y => .mul (mapConst f x) (mapConst f y)
  | .div x y => .div (mapConst f x) (mapConst f y)
  | .neg x => .neg (mapConst f x)
  | .abs x => .abs (mapConst f x)
  | .powNat x n => .powNat (mapConst f x) n
  | .cases p v r => .cases (mapConst f p) (mapConst f v) (mapConst f r)
  | .eq x y => .eq (mapConst f x) (mapConst f y)
  | .lt x y => .lt (mapConst f x) (mapConst f y)
  | .le x y => .le (mapConst f x) (mapConst f y)
  | .not p => .not (mapConst f p)
  | .and p q => .and (mapConst f p) (mapConst f q)
  | .or p q => .or (mapConst f p) (mapConst f q)
  | .imp p q => .imp (mapConst f p) (mapConst f q)
  | .iff p q => .iff (mapConst f p) (mapConst f q)
  | .all t b => .all t (mapConst f b)
  | .ex t b => .ex t (mapConst f b)
  | .guard p e => .guard (mapConst f p) (mapConst f e)
  | .the t b => .the t (mapConst f b)
  | t => t

/-- The definition `j` at the types `τ` in the places of its own: the definition itself
where every type is in its own place. -/
def mkGlobAt (j : Nat) (τ : List (Nat × Ty)) : Tm :=
  let τ := τ.filter fun (n, t) => t != .tvar n
  if τ.isEmpty then .glob j else .globAt j τ

/-- The types inside a term (binder annotations, the types of a constant) changed by `f`. -/
def mapTy (f : Ty → Ty) : Tm → Tm
  | .app g x => .app (mapTy f g) (mapTy f x)
  | .lam t d b => .lam (f t) (mapTy f d) (mapTy f b)
  | .add x y => .add (mapTy f x) (mapTy f y)
  | .sub x y => .sub (mapTy f x) (mapTy f y)
  | .mul x y => .mul (mapTy f x) (mapTy f y)
  | .div x y => .div (mapTy f x) (mapTy f y)
  | .neg x => .neg (mapTy f x)
  | .abs x => .abs (mapTy f x)
  | .powNat x n => .powNat (mapTy f x) n
  | .cases p v r => .cases (mapTy f p) (mapTy f v) (mapTy f r)
  | .undef t => .undef (f t)
  | .eq x y => .eq (mapTy f x) (mapTy f y)
  | .lt x y => .lt (mapTy f x) (mapTy f y)
  | .le x y => .le (mapTy f x) (mapTy f y)
  | .not p => .not (mapTy f p)
  | .and p q => .and (mapTy f p) (mapTy f q)
  | .or p q => .or (mapTy f p) (mapTy f q)
  | .imp p q => .imp (mapTy f p) (mapTy f q)
  | .iff p q => .iff (mapTy f p) (mapTy f q)
  | .all t b => .all (f t) (mapTy f b)
  | .ex t b => .ex (f t) (mapTy f b)
  | .guard p e => .guard (mapTy f p) (mapTy f e)
  | .the t b => .the (f t) (mapTy f b)
  | .constAt i tys => .constAt i (tys.map f)
  | .inst c => .inst (f c)
  | .numAt n t => .numAt n (f t)
  | .globAt i σ => .globAt i (σ.map fun (n, t) => (n, f t))
  | t => t

/-- The term with the type parameters of its types replaced by `ts`. -/
def instPars (ts : List Ty) (t : Tm) : Tm := mapTy (Ty.instPars ts) t

/-- The constants written for every type that the term uses, each with its types. -/
def constsAt : Tm → List (Nat × List Ty)
  | .constAt i tys => [(i, tys)]
  | .app g x => constsAt g ++ constsAt x
  | .lam _ d b => constsAt d ++ constsAt b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => constsAt x ++ constsAt y
  | .neg x | .abs x | .powNat x _ | .not x => constsAt x
  | .cases p v r => constsAt p ++ constsAt v ++ constsAt r
  | .all _ b | .ex _ b | .the _ b => constsAt b
  | _ => []

/-- The classes that the term states of types (`Tm.inst`), wherever they stand in it. -/
def insts : Tm → List Ty
  | .inst c => [c]
  | .app g x => insts g ++ insts x
  | .lam _ d b => insts d ++ insts b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => insts x ++ insts y
  | .neg x | .abs x | .powNat x _ | .not x => insts x
  | .cases p v r => insts p ++ insts v ++ insts r
  | .all _ b | .ex _ b | .the _ b => insts b
  | _ => []

/-- The parameters of the types inside the term (those that `anyTy` looks at), added to `acc`
(each once): `t.anyTy p` is `(parsInto [] t).any` of `p` at the parameters, for a `p` that
depends only on them (`Ty.hasParAt`, and `Ty.hasPar` after `Ty.instPars`). -/
def parsInto : List Nat → Tm → List Nat
  | acc, .constAt _ tys => tys.foldl Ty.parsInto acc
  | acc, .globAt _ σ => σ.foldl (fun a e => Ty.parsInto a e.2) acc
  | acc, .inst c | acc, .numAt _ c | acc, .undef c => Ty.parsInto acc c
  | acc, .app g x => parsInto (parsInto acc g) x
  | acc, .lam t d b => parsInto (parsInto (Ty.parsInto acc t) d) b
  | acc, .add x y | acc, .sub x y | acc, .mul x y | acc, .div x y | acc, .eq x y | acc, .lt x y | acc, .le x y
  | acc, .and x y | acc, .or x y | acc, .imp x y | acc, .iff x y | acc, .guard x y => parsInto (parsInto acc x) y
  | acc, .neg x | acc, .abs x | acc, .powNat x _ | acc, .not x => parsInto acc x
  | acc, .cases c v r => parsInto (parsInto (parsInto acc c) v) r
  | acc, .all t b | acc, .ex t b | acc, .the t b => parsInto (Ty.parsInto acc t) b
  | acc, _ => acc

/-- Whether a type inside the term (a binder annotation, a type of a constant) is as `p` says. -/
def anyTy (p : Ty → Bool) : Tm → Bool
  | .constAt _ tys => tys.any p
  | .globAt _ σ => σ.any fun e => p e.2
  | .inst c | .numAt _ c => p c
  | .app g x => anyTy p g || anyTy p x
  | .lam t d b => p t || anyTy p d || anyTy p b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => anyTy p x || anyTy p y
  | .neg x | .abs x | .powNat x _ | .not x => anyTy p x
  | .cases c v r => anyTy p c || anyTy p v || anyTy p r
  | .undef t => p t
  | .all t b | .ex t b | .the t b => p t || anyTy p b
  | _ => false

/-- Whether the term is about a type that the article binds: it binds one, or uses a
variable or a constant of such a type. Its Lean statement is written by the translator
(`Leanify.Translate`); `denote` has no meaning for it. -/
def typed : Tm → Bool
  | .constAt _ _ | .inst _ | .numAt _ _ | .globAt _ _ => true
  | .app g x => typed g || typed x
  | .lam t d b => t.bound || typed d || typed b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => typed x || typed y
  | .neg x | .abs x | .powNat x _ | .not x => typed x
  | .cases p v r => typed p || typed v || typed r
  | .undef t => t.bound
  | .all t b | .ex t b | .the t b => t.bound || typed b
  | _ => false

/-- Conjunction, implication and universal closure that omit trivial parts.
(`defined` is a definition; omitting `True` keeps it readable.) -/
def mkAnd : Tm → Tm → Tm
  | .tt, q => q
  | p, .tt => p
  | p, q => .and p q

def mkImp : Tm → Tm → Tm
  | _, .tt => .tt
  | .tt, q => q
  | p, q => .imp p q

def mkAll (t : Ty) : Tm → Tm
  | .tt => .tt
  | b => .all t b

/-- `∃! x : t, body`, as `∃ x, body ∧ ∀ y, body[y] → y = x`. -/
def existsUnique (t : Ty) (body : Tm) : Tm :=
  .ex t (.and body (.all t (.imp (shift 1 1 body) (.eq (.loc 0) (.loc 1)))))

/-- The conjuncts of a conjunction. -/
def conjuncts : Tm → List Tm
  | .and p q => conjuncts p ++ conjuncts q
  | .tt => []
  | p => [p]

/-- The syntactic definedness condition of a term (left-to-right, as for TCCs). -/
def defined : Tm → Tm
  | .glob _ | .loc _ | .prim _ | .const _ | .num _ | .tt | .constAt _ _ | .inst _ | .numAt _ _ | .globAt _ _ => .tt
  | .undef _ => .not .tt
  -- `ae p` is meaningful as it stands: the compiler applies it to a definedness
  -- condition, whose truth does not depend on a value that is not defined
  | .app (.prim .ae) _ => .tt
  -- a function written out and applied (`\partial_1 C(u,v)`, a combination of functions
  -- at a point) has to be defined at its argument, not everywhere
  | .app (.app (.lam _ .tt (.lam _ .tt body)) x) y =>
    mkAnd (defined x) (mkAnd (defined y) (subst y 0 (subst x 1 (defined body))))
  | .app (.lam _ .tt body) x => mkAnd (defined x) (subst x 0 (defined body))
  | .app f x => mkAnd (defined f) (defined x)
  -- (a function whose declared domain says that its body is defined, as an integrand
  -- that is defined almost everywhere has it, asks nothing more)
  | .lam t dom body =>
    let d := defined body
    if (conjuncts d).all (conjuncts dom).contains then .tt else mkAll t (mkImp dom d)
  | .neg x | .abs x | .powNat x _ | .not x => defined x
  | .add x y | .sub x y | .mul x y | .eq x y | .lt x y | .le x y | .iff x y =>
      mkAnd (defined x) (defined y)
  | .div x y => mkAnd (defined x) (mkAnd (defined y) (.not (.eq y (.num 0))))
  | .cases c v rest =>
      mkAnd (defined c) (mkAnd (mkImp c (mkAnd (defined v) (agreesDefined rest v)))
        (mkImp (.not c) (defined rest)))
  -- (what `p` itself says need not be asked again under it: `Int(f) ∧ ∫f = 0`)
  | .and p q | .imp p q =>
    let dq := defined q
    mkAnd (defined p) (if (conjuncts dq).all (conjuncts p).contains then .tt else mkImp p dq)
  | .or p q => mkAnd (defined p) (mkImp (.not p) (defined q))
  | .all t body | .ex t body => mkAll t (defined body)
  -- a guard's condition must hold (e.g. an argument lies in the function's domain); what
  -- the guarded term needs beyond what the condition needs is asked too (a condition
  -- about the argument `a` already asks that `a` is defined: it is not asked twice)
  | .guard c e =>
    let dc := defined c
    let de := defined e
    if (conjuncts de).all (conjuncts dc).contains then mkAnd dc c else mkAnd dc (mkAnd c de)
  -- a description denotes only if exactly one object satisfies it
  | .the t body => mkAnd (mkAll t (defined body)) (existsUnique t body)
where
  /-- Later branches that also apply must be defined and agree. -/
  agreesDefined : Tm → Tm → Tm
    | .cases c w rest, v => mkAnd (mkImp c (mkAnd (defined w) (.eq w v))) (agreesDefined rest v)
    | _, _ => .tt

/-- The types that the article binds which the term is about and does not bind itself, in
their order: the types in the term, and the types `tvs i` of each definition `glob i` that
it uses (a definition about a type takes the type as an argument in Lean). -/
def freeTvarsVia (tvs : List (List Nat)) (t : Tm) : List Nat :=
  let rec go (bound : List Nat) : Tm → List Nat
    | .glob i => (tvs.getD i []).filter (!bound.contains ·)
    -- (a definition at other types: the types in the places of its own)
    | .globAt i σ => ((tvs.getD i []).flatMap fun n => match σ.lookup n with
        | some t => t.tvars
        | none => [n]).filter (!bound.contains ·)
    | .constAt _ tys => (tys.flatMap Ty.tvars).filter (!bound.contains ·)
    | .inst c | .numAt _ c => c.tvars.filter (!bound.contains ·)
    | .app g x => go bound g ++ go bound x
    | .lam (.kind n) d b => go (n :: bound) d ++ go (n :: bound) b
    | .lam t d b => t.tvars.filter (!bound.contains ·) ++ go bound d ++ go bound b
    | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
    | .and x y | .or x y | .imp x y | .iff x y | .guard x y => go bound x ++ go bound y
    | .neg x | .abs x | .powNat x _ | .not x => go bound x
    | .cases c v r => go bound c ++ go bound v ++ go bound r
    | .undef t => t.tvars.filter (!bound.contains ·)
    | .all (.kind n) b | .ex (.kind n) b => go (n :: bound) b
    | .all t b | .ex t b | .the t b => t.tvars.filter (!bound.contains ·) ++ go bound b
    | _ => []
  let ns := (go [] t).eraseDups
  -- (in the order of their numbers)
  (List.range ((ns.foldl max 0) + 1)).filter ns.contains

/-- The types that the article binds which the term names and does not bind itself. -/
def freeTvars (t : Tm) : List Nat := freeTvarsVia [] t

/-- The definitions of the article that the term uses. -/
def globs : Tm → List Nat
  | .glob i | .globAt i _ => [i]
  | .app g x => globs g ++ globs x
  | .lam _ d b => globs d ++ globs b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => globs x ++ globs y
  | .neg x | .abs x | .powNat x _ | .not x => globs x
  | .cases c v r => globs c ++ globs v ++ globs r
  | .all _ b | .ex _ b | .the _ b => globs b
  | _ => []

/-- The types of the article that each definition is about and does not bind, in the order
of the definitions: those of its own value, and those of the definitions it uses (which
are before it). -/
def defTvars (values : List Tm) : List (List Nat) :=
  values.foldl (fun acc v => acc ++ [freeTvarsVia acc v]) []

/-- The term at other types: the types `n` that the article binds replaced as `σ` says, in
its binders and constants, and each definition of the article that it uses and that is
about such a type (`tvs`, by `defTvars`) taken at the types that `σ` says. -/
def atTypes (tvs : List (List Nat)) (σ : List (Nat × Ty)) : Tm → Tm
  | .glob j => mkGlobAt j ((tvs.getD j []).filterMap fun n => (σ.lookup n).map fun t => (n, t))
  | .globAt j τ =>
    mkGlobAt j ((tvs.getD j []).filterMap fun n => match τ.lookup n with
      | some t => some (n, t.substTvars σ)
      | none => (σ.lookup n).map fun t => (n, t))
  | .app g x => .app (atTypes tvs σ g) (atTypes tvs σ x)
  | .lam t d b => .lam (t.substTvars σ) (atTypes tvs σ d) (atTypes tvs σ b)
  | .add x y => .add (atTypes tvs σ x) (atTypes tvs σ y)
  | .sub x y => .sub (atTypes tvs σ x) (atTypes tvs σ y)
  | .mul x y => .mul (atTypes tvs σ x) (atTypes tvs σ y)
  | .div x y => .div (atTypes tvs σ x) (atTypes tvs σ y)
  | .neg x => .neg (atTypes tvs σ x)
  | .abs x => .abs (atTypes tvs σ x)
  | .powNat x n => .powNat (atTypes tvs σ x) n
  | .cases p v r => .cases (atTypes tvs σ p) (atTypes tvs σ v) (atTypes tvs σ r)
  | .undef t => .undef (t.substTvars σ)
  | .eq x y => .eq (atTypes tvs σ x) (atTypes tvs σ y)
  | .lt x y => .lt (atTypes tvs σ x) (atTypes tvs σ y)
  | .le x y => .le (atTypes tvs σ x) (atTypes tvs σ y)
  | .not p => .not (atTypes tvs σ p)
  | .and p q => .and (atTypes tvs σ p) (atTypes tvs σ q)
  | .or p q => .or (atTypes tvs σ p) (atTypes tvs σ q)
  | .imp p q => .imp (atTypes tvs σ p) (atTypes tvs σ q)
  | .iff p q => .iff (atTypes tvs σ p) (atTypes tvs σ q)
  | .all t b => .all (t.substTvars σ) (atTypes tvs σ b)
  | .ex t b => .ex (t.substTvars σ) (atTypes tvs σ b)
  | .guard p e => .guard (atTypes tvs σ p) (atTypes tvs σ e)
  | .the t b => .the (t.substTvars σ) (atTypes tvs σ b)
  | .constAt i tys => .constAt i (tys.map (Ty.substTvars σ))
  | .inst c => .inst (c.substTvars σ)
  | .numAt n t => .numAt n (t.substTvars σ)
  | t => t

/-- The definitions of the article that the term takes at other types than their own, each
with these types. -/
def globsAt : Tm → List (Nat × List (Nat × Ty))
  | .globAt i σ => [(i, σ)]
  | .app g x => globsAt g ++ globsAt x
  | .lam _ d b => globsAt d ++ globsAt b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => globsAt x ++ globsAt y
  | .neg x | .abs x | .powNat x _ | .not x => globsAt x
  | .cases c v r => globsAt c ++ globsAt v ++ globsAt r
  | .all _ b | .ex _ b | .the _ b => globsAt b
  | _ => []

/-- Whether each definition is about types of the article: its value is (`Tm.typed`), or a
definition that it uses. -/
def defTyped (values : List Tm) : List Bool :=
  values.foldl (fun acc v => acc ++ [typed v || (globs v).any fun i => acc.getD i false]) []

/-- Whether a term is about types of the article, itself or through the definitions it
uses (`tds`, by `defTyped`): its Lean statement is written by the translator. -/
def typedVia (tds : List Bool) (t : Tm) : Bool := typed t || (globs t).any fun i => tds.getD i false

/-- The set of all elements of a type: `fun _ => True`. -/
def isUniv : Tm → Bool
  | .lam _ .tt .tt => true
  | _ => false

/-- A term about a type that the article binds, without what the whole type makes trivial:
the type as a set is `fun _ => True` (`$g\in G$`, `a subset of $X$`, `a topology on $X$`), so
that a condition stated for a set says nothing for it. A function applied to that set is its
body at it, membership in it is `True`, and `True` is dropped from conjunctions, hypotheses
and quantifiers (a hypothesis whose conclusion became `True` only if it is always
meaningful: its definedness is part of the claim). `fuel` bounds the steps. -/
def dropUniv : Nat → Tm → Tm
  | 0, t => t
  | fuel + 1, t =>
    match t with
    | .app f x =>
      let f' := dropUniv fuel f
      let x' := dropUniv fuel x
      match f' with
      | .lam _ .tt .tt => .tt
      -- (what a noun asks of a type, said of the type)
      | .lam (.kind _) .tt b => dropUniv fuel (subst x' 0 b)
      | .lam _ .tt b => if isUniv x' then dropUniv fuel (subst x' 0 b) else .app f' x'
      | _ => .app f' x'
    | .lam t d b => .lam t (dropUniv fuel d) (dropUniv fuel b)
    | .and p q => mkAnd (dropUniv fuel p) (dropUniv fuel q)
    | .imp p q =>
      let p' := dropUniv fuel p
      match dropUniv fuel q with
      | .tt => if defined p' == .tt then .tt else .imp p' .tt
      | q' => if p' == .tt then q' else .imp p' q'
    | .all t b => mkAll t (dropUniv fuel b)
    | .ex t b => .ex t (dropUniv fuel b)
    | .or p q => .or (dropUniv fuel p) (dropUniv fuel q)
    | .iff p q => .iff (dropUniv fuel p) (dropUniv fuel q)
    | .not p => .not (dropUniv fuel p)
    | .eq x y => .eq (dropUniv fuel x) (dropUniv fuel y)
    | .guard c e => .guard (dropUniv fuel c) (dropUniv fuel e)
    | .the t b => .the t (dropUniv fuel b)
    | t => t

/-- What a compiled claim asserts: it is meaningful, and it holds. -/
def sound (p : Tm) : Tm := .and (defined p) p

/-- A claim has hypotheses: binders with a domain, or conditions. -/
def hasHyps : Tm → Bool
  | .all _ b => hasHyps b
  | .imp _ _ => true
  | _ => false

/-- That the hypotheses of a claim `∀ x, H → ∀ y, H' → C` can hold together:
`∃ x, H ∧ ∃ y, H'`. A claim whose hypotheses cannot all hold is true for an empty
reason, which a proof does not show. -/
def hyps : Tm → Tm
  | .all t b => .ex t (hyps b)
  | .imp p q => if hasHyps q then .and p (hyps q) else p
  | _ => .tt

end Tm

end Leanify
