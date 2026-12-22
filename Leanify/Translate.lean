import Leanify.Meta

/-! # The translator: core terms as Lean statements

A claim about a type that the article binds (`Let $G$ be a group and let $g,h\in G$. Then
$(gh)^{-1}=h^{-1}g^{-1}$.`) is a core term with a binder of the type, the classes that its
noun asks as hypotheses, and constants of the vocabulary at the type:

    ∀ G : kind 0, inst (Group G) → ∀ g h : G, inv (mul g h) = mul (inv h) (inv g)

This module writes such a term as the Lean statement that a reader of Mathlib expects,

    ∀ (G : Type) [Group G] (g h : G), (g * h)⁻¹ = h⁻¹ * g⁻¹

by one rule for each construction of the core language:

* a binder of a type is `∀ (G : Type)`; a class asked of it is an instance binder
  `[Group G]`, in the scope of the binder's body, where Lean finds it;
* a variable of a class at a type (`τ : TopologicalSpace X`, a structure that the article
  names) is an ordinary variable. It is **not** an instance: a notion that is about it takes
  it as an argument (`IsOpen[τ] U`), and a notion without one (`IsOpen U`) is about the
  structure bound with the type, or is refused if there is none;
* a constant of the vocabulary is the Lean declaration that the vocabulary names, at the
  types of the term; the classes in its signature are found by Lean's instance search among
  the instances that the binders of the claim have bound and Mathlib's own;
* a definition of the article about types (`central`, of the elements of a group) is a Lean
  definition that takes these types and their classes as its first arguments, and is used
  at the types of the term in the same way (`central h` for `h` in an abelian group `H`);
* everything else (connectives, quantifiers, equality, the arithmetic of real numbers) is
  the Lean construction of the same name.

The translator is a deterministic program. It does not choose between readings (the
compiler has fixed the term) and it proves nothing; where Lean does not accept what it
writes (a class that is not there), it reports that and writes no statement. The statement
of a claim about bound types is what this program writes: unlike the statements of claims
about the fixed types, which the kernel ties to `denote` by `rfl`, it is trusted. What
keeps it honest is that it is small, that each rule is the obvious one, and the tests of
`tests/Types`, which compare its statements with the ones written by hand. -/

namespace Leanify.Translate
open Lean Meta Elab Term

/-- A core type in a compact form, for messages. -/
def showTy : Ty → String
  | .real => "ℝ" | .prop => "Prop" | .fn a b => "(" ++ showTy a ++ " → " ++ showTy b ++ ")"
  | .base k => s!"base{k}" | .tvar n => s!"T{n}" | .kind n => s!"Type{n}" | .par j => s!"par{j}"
  | .tcon c => s!"class{c}" | .tapp f a => showTy f ++ " " ++ showTy a

/-- A core term in a compact form, for messages (`#i` is the `i`-th variable around it). -/
partial def showTm : Tm → String
  | .glob i => s!"def{i}" | .loc i => s!"#{i}" | .const i => s!"c{i}"
  | .constAt i tys => s!"c{i}@{tys.map showTy}" | .prim _ => "prim" | .num n => toString n
  | .app f x => "(" ++ showTm f ++ " " ++ showTm x ++ ")"
  | .lam t d b => "(fun : " ++ showTy t ++ " | " ++ showTm d ++ " => " ++ showTm b ++ ")"
  | .all t b => "(∀ : " ++ showTy t ++ ", " ++ showTm b ++ ")"
  | .ex t b => "(∃ : " ++ showTy t ++ ", " ++ showTm b ++ ")"
  | .the t b => "(the : " ++ showTy t ++ ", " ++ showTm b ++ ")"
  | .eq x y => "(" ++ showTm x ++ " = " ++ showTm y ++ ")"
  | .lt x y => "(" ++ showTm x ++ " < " ++ showTm y ++ ")"
  | .le x y => "(" ++ showTm x ++ " ≤ " ++ showTm y ++ ")"
  | .imp x y => "(" ++ showTm x ++ " → " ++ showTm y ++ ")"
  | .and x y => "(" ++ showTm x ++ " ∧ " ++ showTm y ++ ")"
  | .or x y => "(" ++ showTm x ++ " ∨ " ++ showTm y ++ ")"
  | .iff x y => "(" ++ showTm x ++ " ↔ " ++ showTm y ++ ")"
  | .not x => "¬" ++ showTm x
  | .add x y => "(" ++ showTm x ++ " + " ++ showTm y ++ ")"
  | .sub x y => "(" ++ showTm x ++ " - " ++ showTm y ++ ")"
  | .mul x y => "(" ++ showTm x ++ " * " ++ showTm y ++ ")"
  | .div x y => "(" ++ showTm x ++ " / " ++ showTm y ++ ")"
  | .neg x => "-" ++ showTm x | .abs x => "|" ++ showTm x ++ "|"
  | .powNat x n => showTm x ++ s!"^{n}"
  | .cases c v r => "(if " ++ showTm c ++ " then " ++ showTm v ++ " else " ++ showTm r ++ ")"
  | .undef _ => "undefined" | .tt => "True"
  | .guard c e => "(" ++ showTm e ++ " where " ++ showTm c ++ ")"
  | .inst c => "[" ++ showTy c ++ "]"
  | .numAt n t => s!"({n} : {showTy t})"
  | .globAt i σ => s!"def{i}@{σ.map fun (n, t) => s!"T{n}:=" ++ showTy t}"

/-- A Lean name from its text (`Leanify.Types.mul`). -/
def nameOf (c : Codes) : Name :=
  ((Codes.toString c).splitOn ".").foldl (fun n s => Name.mkStr n s) Name.anonymous

/-- What the translator knows while it writes a statement. -/
structure Ctx where
  vocab : Vocab
  /-- The types that the article binds, with their letters and classes. -/
  tyVars : List (Codes × List Ty) := []
  /-- The article's definitions as Lean constants, each with the types of the article that
  it is about (its leading arguments, in their order). -/
  globs : Array (Expr × List Nat) := #[]
  /-- The Lean types bound for the types of the article, by their numbers. -/
  bound : List (Nat × Expr) := []
  /-- The letters of the article for the variables that a claim binds first, by the number
  of variables bound around each (`Claim.vars`). -/
  names : List (Nat × Name) := []
  /-- The letters that the claims of the article have for their variables: no name of a
  variable without a letter (one that a formula binds), which would read as that letter. -/
  avoid : List Name := []
  /-- The hypotheses in scope, as Lean variables: bound only where a value of the claim needs
  a proof of its condition (`proofArg`). -/
  hyps : List Expr := []

/-- The names of bound variables, by depth. -/
def varNames : Array String := #["x", "y", "z", "s", "t", "a", "b", "p", "q", "w", "k", "m"]

def varName (depth : Nat) : Name :=
  if h : depth < varNames.size then Name.mkSimple varNames[depth]
  else Name.mkSimple s!"v{depth - varNames.size + 1}"

/-- The name of the variable bound inside `depth` others: its letter in the article, where
the claim has it; else one of `varNames` that is no letter of a variable of a claim. -/
def Ctx.varName (C : Ctx) (depth : Nat) : Name :=
  match C.names.lookup depth with
  | some n => n
  | none =>
    if C.names.isEmpty && C.avoid.isEmpty then Translate.varName depth else
    let pool := varNames.toList.filter fun v =>
      !C.names.any (·.2 == Name.mkSimple v) && !C.avoid.contains (Name.mkSimple v)
    match pool[depth]? with
    | some v => Name.mkSimple v
    | none => Name.mkSimple s!"v{depth + 1}"

/-- A letter of the article as the name of a Lean variable: a Latin letter, a Greek one
(not `λ`, `Π`, `Σ`, which Lean reads otherwise), with primes or a subscript of digits or of
one letter. None for another symbol. -/
def letterName (c : Codes) : Option Name :=
  let greek : List (String × String) := [("alpha", "α"), ("beta", "β"), ("gamma", "γ"), ("delta", "δ"),
    ("epsilon", "ε"), ("varepsilon", "ε"), ("zeta", "ζ"), ("eta", "η"), ("theta", "θ"), ("vartheta", "ϑ"),
    ("iota", "ι"), ("kappa", "κ"), ("mu", "μ"), ("nu", "ν"), ("xi", "ξ"), ("pi", "π"), ("rho", "ρ"),
    ("varrho", "ρ"), ("sigma", "σ"), ("tau", "τ"), ("upsilon", "υ"), ("phi", "φ"), ("varphi", "φ"),
    ("chi", "χ"), ("psi", "ψ"), ("omega", "ω"), ("Gamma", "Γ"), ("Delta", "Δ"), ("Theta", "Θ"),
    ("Lambda", "Λ"), ("Xi", "Ξ"), ("Phi", "Φ"), ("Psi", "Ψ"), ("Omega", "Ω")]
  -- the letter, its primes, its subscript
  let (base, rest) : String × List Char := match c.map Char.ofNat with
    | '\\' :: body =>
      let nm := body.takeWhile Char.isAlpha
      ((greek.lookup (String.ofList nm)).getD "", body.drop nm.length)
    | ch :: more => if ch.isAlpha then (String.ofList [ch], more) else ("", [])
    | [] => ("", [])
  if base.isEmpty then none else
  let primes := rest.takeWhile (· == '\'')
  let pre := base ++ String.ofList primes
  match rest.drop primes.length with
  | [] => some (Name.mkSimple pre)
  | '_' :: sub =>
    let sub := match sub with
      | '{' :: more => if more.getLast? == some '}' then more.dropLast else sub
      | _ => sub
    if !sub.isEmpty && sub.all Char.isDigit then
      some (Name.mkSimple (pre ++ String.ofList (sub.map fun ch => Char.ofNat (0x2080 + (ch.toNat - 48)))))
    else match sub with
      | [ch] => if ch.isAlpha then some (Name.mkSimple (pre ++ "_" ++ String.ofList [ch])) else none
      | _ => none
  | _ => none

/-- The names of the variables that a claim binds first, from their letters (`shift`: the
number of types that are bound around the claim here). A letter that is no name, or that
another variable or a type of the article has, is left out. -/
def claimNames (C : Ctx) (shift : Nat) (vars : List Codes) : List (Nat × Name) :=
  let tyNames : List Name := C.tyVars.filterMap fun (k, _) => letterName k
  (vars.zipIdx.foldl (fun (acc : List (Nat × Name)) (v, i) =>
    match letterName v with
    | some n => if acc.any (·.2 == n) || tyNames.contains n then acc else acc ++ [(i + shift, n)]
    | none => acc) [])

/-- The name of the type `n` of the article: its letter, where that is a Lean identifier. A
type without such a letter (`there is a trivial group`, `$G'$`) has a Greek letter, the first
for the first such type of the article. -/
def typeName (C : Ctx) (n : Nat) : Name :=
  let isLetter (k : Codes) : Bool :=
    let s := Codes.toString k
    !s.isEmpty && s.all Char.isAlpha
  match C.tyVars[n]? with
  | some (k, _) =>
    if isLetter k then Name.mkSimple (Codes.toString k) else
    let rank := ((C.tyVars.take n).filter fun (k', _) => !isLetter k').length
    match #["α", "β", "γ", "δ", "ε", "ζ", "η", "θ"][rank]? with
    | some g => Name.mkSimple g
    | none => Name.mkSimple s!"T{n}"
  | none => Name.mkSimple s!"T{n}"

/-- A constant by its Lean name, at universe levels that Lean finds. -/
def leanConst (what : String) (c : Codes) : MetaM Expr := do
  if c.isEmpty then throwError "the vocabulary names no Lean meaning for {what}"
  let n := nameOf c
  unless (← getEnv).contains n do
    throwError "the Lean meaning {n} of {what} is not there: import the module that defines it"
  mkConstWithFreshMVarLevels n

/-- `e` at the types `tys`: its leading arguments that are types take them in order, and the
classes between them are found by Lean among the instances in scope. -/
def atTypes (what : MessageData) (e : Expr) (tys : List Expr) : MetaM Expr := do
  let mut e := e
  let mut ty ← inferType e
  let mut rest := tys
  let mut fuel := 64
  while fuel > 0 do
    fuel := fuel - 1
    let .forallE _ d b bi ← whnf ty | break
    if bi.isInstImplicit then
      let d ← instantiateMVars d
      let inst ← try synthInstance d catch _ =>
        throwError "{what} needs {d}, which the types of the claim do not have"
      e := mkApp e inst
      ty := b.instantiate1 inst
    else if (← whnf d).isSort then
      match rest with
      | a :: more =>
        unless ← isDefEq d (← inferType a) do
          throwError "{what} is not stated for the type {a}"
        e := mkApp e a
        ty := b.instantiate1 a
        rest := more
      | [] => break
    -- (an implicit argument that is no type, the objects `{X Y : C}` of a morphism `X ⟶ Y`:
    -- found from the arguments that follow, `applyArg`)
    else if bi.isImplicit && rest.isEmpty then
      let m ← mkFreshExprMVar d
      e := mkApp e m
      ty := b.instantiate1 m
    else break
  unless rest.isEmpty do throwError "{what} takes fewer types than the claim gives it"
  instantiateMVars e

/-- `f x`, where the type of `f` may wait for implicit arguments (`atTypes`): the type that
`f` expects is the type of `x`, which fixes them. -/
def applyArg (f x : Expr) : MetaM Expr := do
  if !f.hasExprMVar then return mkApp f x
  let fty ← whnf (← instantiateMVars (← inferType f))
  if let .forallE _ d _ _ := fty then
    unless ← isDefEq d (← inferType x) do
      throwError "{f} is said of {x}, which is {← inferType x} and not {d}"
  instantiateMVars (mkApp f x)

/-- A proof of `d` from the hypotheses in scope: one of them, or a part of one that is a
conjunction (`h.1`, `h.2.1`, …), whose type is `d`; a conjunction `d` by proofs of its parts;
else, where `d` is a class, its instance
(a hypothesis that is a class is one, since Lean binds it as a local instance). -/
partial def proofIn (hs : List Expr) (d : Expr) : MetaM (Option Expr) := do
  let rec go (h : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    let t ← whnfR (← inferType h)
    if ← withNewMCtxDepth (isDefEq t d) then return some h
    match fuel, t.getAppFn, t.getAppArgs with
    | fuel + 1, .const ``And _, #[a, b] =>
      if let some p ← go (mkApp3 (mkConst ``And.left) a b h) fuel then return some p
      go (mkApp3 (mkConst ``And.right) a b h) fuel
    | _, _, _ => return none
  for h in hs do
    if let some p ← go h 8 then return some p
  if (← whnfR d).isAppOfArity ``And 2 then
    let d ← whnfR d
    if let some a ← proofIn hs d.appFn!.appArg! then
      if let some b ← proofIn hs d.appArg! then
        return some (mkApp4 (mkConst ``And.intro) d.appFn!.appArg! d.appArg! a b)
  if (← isClass? d).isSome then
    try return some (← synthInstance d) catch _ => pure ()
  return none

/-- A value whose Lean meaning takes a proof of its condition after its arguments (a
morphism built from morphisms that make a square commute, `coequalizer.desc k w`): the
condition is what the entry's domain asks of every use (a guard, stated in `meaningfulK`),
and the proof is the hypothesis of the claim that says it (`Ctx.hyps`), or an instance.
No core term is a proof, so no value that the translator writes otherwise has a type that
takes one. -/
partial def proofArg (hs : List Expr) (e : Expr) : MetaM Expr := do
  let ty ← whnf (← instantiateMVars (← inferType e))
  if let .forallE _ d _ _ := ty then
    if ← isProp d then
      let d ← instantiateMVars d
      match ← proofIn hs d with
      | some p => return ← proofArg hs (mkApp e p)
      | none => throwError "the condition {d} of {e} is not a hypothesis of the claim"
  pure e

/-- The Lean type of a core type. -/
partial def tyExpr (C : Ctx) : Ty → MetaM Expr
  | .real => leanConst "the real numbers" (w!"Real")
  | .prop => pure (mkSort Level.zero)
  -- (a set of elements, where Mathlib is there: `Set X`, which is `X → Prop`)
  | .fn a .prop => do
    let A ← tyExpr C a
    if (← getEnv).contains `Set then mkAppOptM `Set #[some A] else mkArrow A (mkSort Level.zero)
  -- (a relation between the elements of one type: `X → X → Prop`, which `X → Set X` is)
  | .fn a (.fn b .prop) => do
    let A ← tyExpr C a
    if a == b then mkArrow A (← mkArrow A (mkSort Level.zero)) else mkArrow A (← tyExpr C (.fn b .prop))
  | .fn a b => do mkArrow (← tyExpr C a) (← tyExpr C b)
  | .base k => do
    let (t, _) := C.vocab.typeLean.getD k ([], [])
    leanConst s!"its type {Codes.toString (C.vocab.types.getD k [])}" t
  | .tvar n =>
    match C.bound.lookup n with
    | some e => pure e
    | none => throwError "a type of the article (number {n}) is used where no binder of the claim binds it"
  | .kind _ => pure (mkSort (Level.succ Level.zero))
  | .par j => throwError "a type parameter (number {j}) of the vocabulary is left in a claim"
  -- a class at types (`Group G`, `CompactSpace X`): the classes that its own signature asks
  -- (the topology of `CompactSpace X`) are found among the instances in scope
  | t@(.tcon _) | t@(.tapp _ _) => do
    let some (c, args) := t.conApp | throwError "a type that is not a class of the vocabulary at types"
    let some tc := C.vocab.tycons[c]? | throwError "the vocabulary has no class number {c}"
    let head ← leanConst s!"the class {Codes.toString tc.name}" tc.lean
    let as ← args.mapM (tyExpr C)
    atTypes m!"{head}" head as

/-- A meaning of the vocabulary that is an abbreviation (`Leanify.Types.mul x y` for
`x * y`) written out, so that the statement has Mathlib's own notation. -/
def tidy (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  match e.getAppFn with
  | .const n _ =>
    if n.getRoot == `Leanify && (← isReducible n) then
      match ← unfoldDefinition? e with
      | some e' => pure e'.headBeta
      | none => pure e
    else pure e
  | _ => pure e

/-- The names of the Lean meanings of the core prelude (`Leanify.Denote`). -/
def primName : Prim → Option Name
  | .hasDerivWithin => some `Leanify.Prelude.hasDerivWithin
  | .intervalIntegral => some `Leanify.Prelude.intervalIntegral
  | .intervalIntegrable => some `Leanify.Prelude.intervalIntegrable
  | .integralOn => some `Leanify.Prelude.integralOn
  | .integrableOn => some `Leanify.Prelude.integrableOn
  | .ae => some `Leanify.Prelude.ae
  | .compact2 => some `Leanify.Prelude.compact2
  | .convex2 => some `Leanify.Prelude.convex2
  | .symm2 => some `Leanify.Prelude.symm2
  | .continuousOn => some `Leanify.Prelude.continuousOn
  | .concaveOn => some `Leanify.Prelude.concaveOn
  | .strictMonoOn => some `Leanify.Prelude.strictMonoOn
  | .fnProp k => some <| match k with
    | .convex => `Leanify.Prelude.convexOn | .strictConvex => `Leanify.Prelude.strictConvexOn
    | .strictConcave => `Leanify.Prelude.strictConcaveOn | .strictAnti => `Leanify.Prelude.strictAntiOn
    | .monotone => `Leanify.Prelude.monotoneOn | .antitone => `Leanify.Prelude.antitoneOn
    | .bounded => `Leanify.Prelude.boundedOn | .nonneg => `Leanify.Prelude.nonnegOn
    | .pos => `Leanify.Prelude.posOn | .differentiable => `Leanify.Prelude.differentiableOn
    | .contDiff => `Leanify.Prelude.contDiffOn | .injective => `Leanify.Prelude.injOn
    | .lowerSemicont => `Leanify.Prelude.lowerSemicontinuousOn
    | .upperSemicont => `Leanify.Prelude.upperSemicontinuousOn | .lipschitz => `Leanify.Prelude.lipschitzOn
  | .setProp k => some <| match k with
    | .closed => `Leanify.Prelude.closed2 | .isOpen => `Leanify.Prelude.open2
    | .bounded => `Leanify.Prelude.bounded2 | .connected => `Leanify.Prelude.connected2
  | .realFn k => some <| match k with
    | .exp => `Real.exp | .log => `Real.log | .sin => `Real.sin | .cos => `Real.cos | .tan => `Real.tan
  | .pi => some `Real.pi
  | .isInt => some `Leanify.Prelude.isInt
  | .isNat => some `Leanify.Prelude.isNat
  | .floor => some `Leanify.Prelude.floor
  | .ceil => some `Leanify.Prelude.ceil
  | .finSum => some `Leanify.Prelude.finSum
  | .finProd => some `Leanify.Prelude.finProd
  | .sumOn => some `Leanify.Prelude.sumOn
  | .prodOn => some `Leanify.Prelude.prodOn
  | .series => some `Leanify.Prelude.series
  | .seriesConv => some `Leanify.Prelude.seriesConv
  | .limAt => some `Leanify.Prelude.limAt
  | .limAtConv => some `Leanify.Prelude.limAtConv
  | .limTop => some `Leanify.Prelude.limTop
  | .limTopConv => some `Leanify.Prelude.limTopConv
  | .factorial => some `Leanify.Prelude.factorial
  | .binom => some `Leanify.Prelude.binom
  | .zpow => some `Leanify.Prelude.zpow
  | .cardIs => some `Leanify.Prelude.cardIs
  | _ => none

/-- The hypotheses of an implication or the parts of a conjunction, one by one, with what
a noun asks of a type said of the type (`(fun G => inst (Group G)) G` is `inst (Group G)`). -/
partial def parts : Tm → List Tm
  | .and p q => parts p ++ parts q
  | .app (.lam (.kind _) .tt b) x => parts (Tm.subst x 0 b)
  | .tt => []
  | p => [p]

/-- A core term with its functions applied (`(fun x => φ x) a` is `φ a`) and without the
marks of where it is defined (`Tm.guard`: definedness is stated apart, as `meaningfulK`).
Both leave the statement what it is: Lean's own terms are the same up to `β`. A part that
is `True` once the marks are gone is left out (`p ∧ True` is `p`; `p → True` and `∀ x, True`
are `True`): what a subset of the whole type says of its elements, which the marks kept. -/
partial def betaNorm : Tm → Tm
  | .app f x =>
    match betaNorm f with
    | .lam _ _ b => betaNorm (Tm.subst (betaNorm x) 0 b)
    | f' => .app f' (betaNorm x)
  | .guard _ e => betaNorm e
  | .lam t d b => .lam t d (betaNorm b)
  | .add x y => .add (betaNorm x) (betaNorm y)
  | .sub x y => .sub (betaNorm x) (betaNorm y)
  | .mul x y => .mul (betaNorm x) (betaNorm y)
  | .div x y => .div (betaNorm x) (betaNorm y)
  | .neg x => .neg (betaNorm x)
  | .abs x => .abs (betaNorm x)
  | .powNat x n => .powNat (betaNorm x) n
  | .cases c v r => .cases (betaNorm c) (betaNorm v) (betaNorm r)
  | .eq x y => .eq (betaNorm x) (betaNorm y)
  | .lt x y => .lt (betaNorm x) (betaNorm y)
  | .le x y => .le (betaNorm x) (betaNorm y)
  | .not p => .not (betaNorm p)
  -- (what is `True` once the marks are gone says nothing: `p ∧ True` is `p`, `p → True` and
  -- `∀ x, True` are `True`; the condition under which a term is defined is stated apart)
  | .and p q => Tm.mkAnd (betaNorm p) (betaNorm q)
  | .or p q => .or (betaNorm p) (betaNorm q)
  | .imp p q => (match betaNorm q with
    | .tt => .tt
    | q' => .imp (betaNorm p) q')
  | .iff p q => .iff (betaNorm p) (betaNorm q)
  | .all t b => Tm.mkAll t (betaNorm b)
  | .ex t b => .ex t (betaNorm b)
  | .the t b => .the t (betaNorm b)
  | t => t

/-- A variable of the type `T` in the body `k`. A variable whose type is a class (a
structure that the article names) is not an instance: Lean does not find it by itself. -/
def withVar {α : Type} (n : Name) (T : Expr) (k : Expr → TermElabM α) : TermElabM α :=
  withLocalDeclD n T fun v =>
    withTheReader Meta.Context
      (fun c => { c with localInstances := c.localInstances.filter (·.fvar != v) }) (k v)

/-- `x : X ⟶ Y` as an element of the type `A` of a set, where `A` is the type of all the
morphisms with their ends, `Σ X Y, X ⟶ Y` (a morphism variable of an indexed sort is bound at
`X ⟶ Y`, `guardType`; a set of morphisms is a set of the sort's objects): `⟨X, Y, x⟩`, where
that is an element of `A`. -/
def withEnds (A x : Expr) : MetaM (Option Expr) := do
  let A' ← whnf A
  -- (`A = @Sigma C β` with `β = fun X => Σ Y, X ⟶ Y`: the families are the sort's, not found from `x`,
  -- whose ends may be equal, `𝟙 X : X ⟶ X`)
  let .app (.app (.const ``Sigma _) α) β := A' | return none
  let xty ← instantiateMVars (← inferType x)
  if ← isDefEq xty A then return none
  -- (the ends of the morphism: the last two arguments of its type, `@Quiver.Hom C _ X Y`)
  let n := xty.getAppNumArgs
  if n < 2 then return none
  let src := xty.getArg! (n - 2)
  let tgt := xty.getArg! (n - 1)
  try
    let d ← whnf (mkApp β src)
    unless d.isAppOfArity ``Sigma 2 do return none
    let inner ← mkAppOptM ``Sigma.mk #[some (d.getArg! 0), some (d.getArg! 1), some tgt, some x]
    let e ← mkAppOptM ``Sigma.mk #[some α, some β, some src, some inner]
    if ← isDefEq (← inferType e) A then return some e
    return none
  catch _ => return none

/-- `x = y`. An equation of two morphisms of one category is one of morphisms with their ends (the
elements of the sort, `Σ X Y, X ⟶ Y`): where Lean sees that the ends are the same, it is the equation
in `X ⟶ Y`, which says the same; where it does not (`f : A ⟶ B` and the first morphism `T.mor₁ :
T.obj₁ ⟶ T.obj₂` of a triangle), it is `⟨A, B, f⟩ = ⟨T.obj₁, T.obj₂, T.mor₁⟩`: the ends are equal, and
the morphisms are. -/
def equation (x y : Expr) : MetaM Expr := do
  let tx ← instantiateMVars (← inferType x)
  let ty ← instantiateMVars (← inferType y)
  if ← isDefEq tx ty then return ← mkEq x y
  let hom (t : Expr) : MetaM (Option (Expr × Expr)) := do
    let t ← whnfR t
    pure (if t.isAppOfArity `Quiver.Hom 4 then some (t.getArg! 0, t.getArg! 1) else none)
  match ← hom tx, ← hom ty with
  | some (C, q), some (C', q') => do
    unless (← isDefEq C C') && (← isDefEq q q') do return ← mkEq x y
    let A ← withLocalDeclD `X C fun X => withLocalDeclD `Y C fun Y => do
      let h ← mkAppOptM `Quiver.Hom #[some C, some q, some X, some Y]
      let inner ← mkAppM ``Sigma #[← mkLambdaFVars #[Y] h]
      mkAppM ``Sigma #[← mkLambdaFVars #[X] inner]
    match ← withEnds A x, ← withEnds A y with
    | some x', some y' => mkEq x' y'
    | _, _ => mkEq x y
  | some _, none => do
    let some x' ← withEnds ty x | mkEq x y
    mkEq x' y
  | none, some _ => do
    let some y' ← withEnds tx y | mkEq x y
    mkEq x y'
  | none, none => mkEq x y

/-- The Lean expression of a core term; `ls` are the variables bound around it, the nearest
first. -/
partial def term (C : Ctx) (ls : List Expr) : Tm → TermElabM Expr
  | .glob i => do
    let some (g, ns) := C.globs[i]? | throwError "the article has no definition number {i}"
    let tys ← ns.mapM fun n => tyExpr C (.tvar n)
    atTypes m!"the definition {g}" g tys
  -- (a definition about types of the article at other types: the same Lean definition, which
  -- takes its types as its first arguments; the classes it was stated with are found by
  -- Lean on the types it is given)
  | .globAt i σ => do
    let some (g, ns) := C.globs[i]? | throwError "the article has no definition number {i}"
    let tys ← ns.mapM fun n => tyExpr C ((σ.lookup n).getD (.tvar n))
    atTypes m!"the definition {g}" g tys
  | .loc i =>
    match ls[i]? with
    | some v => pure v
    | none => throwError "a variable (number {i}) is used where nothing binds it"
  | .const i => do
    leanConst s!"its constant {i} ({Codes.toString (C.vocab.constNames.getD i [])})" (C.vocab.constLean.getD i [])
  | .constAt i tys => do
    let c ← leanConst s!"its constant {i} ({Codes.toString (C.vocab.constNames.getD i [])})" (C.vocab.constLean.getD i [])
    let ts ← tys.mapM fun t => tyExpr C t
    let e ← atTypes m!"{c}" c ts
    -- (the inclusion of a domain that is Lean's subtype, as a map: `Subtype.val`)
    if C.vocab.constIncl.getD i [] == w!"inclusion" then
      if let some t0 := ts.head? then
        let t0 ← whnf t0
        if t0.isAppOfArity ``Subtype 2 then
          let v ← mkAppOptM ``Subtype.val #[t0.getArg! 0, t0.getArg! 1]
          if ← isDefEq v e then return v
    -- (the projections and the pairing of Lean's product, as maps)
    let role := C.vocab.constIncl.getD i []
    if role == w!"first" || role == w!"second" || role == w!"pair" then
      if let some t0 := ts.head? then
        let t0 ← whnf t0
        if t0.isAppOfArity ``Prod 2 then
          let lean : Name := if role == w!"first" then ``Prod.fst else if role == w!"second" then ``Prod.snd else ``Prod.mk
          let v ← mkAppOptM lean #[t0.getArg! 0, t0.getArg! 1]
          if ← isDefEq v e then return v
    pure e
  | .prim p =>
    match primName p with
    | some n => do
      unless (← getEnv).contains n do throwError "the meaning {n} of the core is not there: import Leanify.Denote"
      mkConstWithFreshMVarLevels n
    | none => throwError "a notion of the core for functions of several variables is not translated"
  | .app (.app (.prim .rpow) x) y => do mkAppM ``HPow.hPow #[← term C ls x, ← term C ls y]
  | .app (.app (.prim .min) x) y => do mkAppM ``Min.min #[← term C ls x, ← term C ls y]
  | .app (.app (.prim .max) x) y => do mkAppM ``Max.max #[← term C ls x, ← term C ls y]
  -- (what a noun asks of a type, said of the type)
  | .app (.lam (.kind _) .tt b) x => term C ls (Tm.subst x 0 b)
  | .app f x => do
    let f' ← term C ls f
    let x' ← term C ls x
    -- (the object that an element of a domain is: the inclusion of Lean's subtype is
    -- `Subtype.val`, written `↑a`)
    if let .constAt i _ := f then
      if C.vocab.constIncl.getD i [] == w!"inclusion" then
        if (← whnf (← inferType x')).isAppOf ``Subtype then
          let v ← mkAppM ``Subtype.val #[x']
          if ← isDefEq v (mkApp f' x') then return v
      -- (a component of a pair of Lean's product: `p.1`, `p.2`)
      let role := C.vocab.constIncl.getD i []
      if role == w!"first" || role == w!"second" then
        if (← whnf (← inferType x')).isAppOfArity ``Prod 2 then
          let v ← mkAppM (if role == w!"first" then ``Prod.fst else ``Prod.snd) #[x']
          if ← isDefEq v (mkApp f' x') then return v
      -- (the maps of Mathlib's opposite category, where the opposite that the reading binds is
      -- `Cᵒᵖ` (`builtOpposite`): `Opposite.op X`, `Opposite.unop X`, `f.op`, `f.unop`, `F.op`)
      if role == w!"op" || role == w!"unop" || role == w!"hom op" || role == w!"hom unop" || role == w!"functor op" then
        let lean : Name := if role == w!"op" then `Opposite.op else if role == w!"unop" then `Opposite.unop
          else if role == w!"hom op" then `Quiver.Hom.op else if role == w!"hom unop" then `Quiver.Hom.unop
          else `CategoryTheory.Functor.op
        if (← getEnv).contains lean then
          let e ← applyArg f' x'
          let v? ← try some <$> mkAppM lean #[x'] catch _ => pure none
          if let some v := v? then
            if ← isDefEq v e then return v
      -- (a constant of the vocabulary that is its argument, a reducible definition: a mark
      -- of the reading, such as the relation that a quotient is taken by)
      if let .const c _ := f'.getAppFn then
        if ← isReducible c then
          if (← whnfR (mkApp f' x')) == x' then return x'
    -- (an element of a set: `x ∈ U`, `y ∈ f '' A`; a set given by a condition is that
    -- condition of the element)
    -- (of the set of a structure, `x ∈ ↑H`: of the structure, `x ∈ H`, which is the same
    -- by definition)
    if f'.isAppOf `SetLike.coe && f'.getAppNumArgs == 4 then
      mkAppM ``Membership.mem #[f'.appArg!, x']
    else if !f'.isLambda && !f'.isAppOf `setOf && (← whnfR (← inferType f')).isAppOfArity `Set 1 then
      -- (a morphism `f : X ⟶ Y` in a set of morphisms of a category, whose objects are the morphisms
      -- with their ends, `Σ X Y, X ⟶ Y` (`Leanify.Types.ArrowsOf`): the morphism with its ends,
      -- `⟨X, Y, f⟩`)
      if let some x'' ← withEnds (← whnfR (← inferType f')).appArg! x' then
        return ← mkAppM ``Membership.mem #[f', x'']
      mkAppM ``Membership.mem #[f', x']
    else
      -- (the pair of two objects, of Lean's product: `(a, b)`)
      if let .app (.constAt i _) _ := f then
        if C.vocab.constIncl.getD i [] == w!"pair" && f'.isApp then
          let e := mkApp f' x'
          if (← whnf (← inferType e)).isAppOfArity ``Prod 2 then
            let v ← mkAppM ``Prod.mk #[f'.appArg!, x']
            if ← isDefEq v e then return v
      tidy (← proofArg C.hyps (← applyArg f' x'))
  | .lam (.kind n) _ b => do
    withLocalDeclD (typeName C n) (mkSort (Level.succ Level.zero)) fun α => do
      mkLambdaFVars #[α] (← term { C with bound := (n, α) :: C.bound } (α :: ls) b)
  | .lam ty d b => do
    let f ← withVar (C.varName ls.length) (← tyExpr C ty) fun v => do
      let body ← term C (v :: ls) b
      let f ← mkLambdaFVars #[v] body
      -- (a set given by a condition: `{x | …}`)
      if (← getEnv).contains `setOf && (← isProp body) then mkAppM `setOf #[f] else pure f
    -- a set built from sets, in Mathlib's notation (`U ∩ V`, `Uᶜ`, `Set.univ`) where that is
    -- the same set by definition; else as the condition says it
    if !(← getEnv).contains `Set.univ || d != .tt then return f
    let free (u : Tm) : Option Tm := if Tm.shift 1 0 (Tm.subst (.num 0) 0 u) == u then some (Tm.subst (.num 0) 0 u) else none
    let mem (p : Tm) : Option Tm := match p with
      | .app u (.loc 0) => free u
      | _ => none
    let nice : Option (TermElabM Expr) := match b with
      | .tt => some do mkAppOptM `Set.univ #[some (← tyExpr C ty)]
      | .not .tt => some do mkAppOptM ``EmptyCollection.emptyCollection #[some (← tyExpr C (.fn ty .prop)), none]
      | .and p (.not q) => match mem p, mem q with
        | some u, some w => some do mkAppM ``SDiff.sdiff #[← term C ls u, ← term C ls w]
        | _, _ => none
      | .and p q => match mem p, mem q with
        | some u, some w => some do mkAppM ``Inter.inter #[← term C ls u, ← term C ls w]
        | _, _ => none
      | .or p q => match mem p, mem q with
        | some u, some w => some do mkAppM ``Union.union #[← term C ls u, ← term C ls w]
        | _, _ => none
      | .not p => match mem p with
        | some u => some do mkAppM (if (← getEnv).contains `Compl.compl then `Compl.compl else `HasCompl.compl) #[← term C ls u]
        | none => none
      -- (`x ↦ g (f x)`: the composition `g ∘ f`)
      | .app u (.app w (.loc 0)) => match free u, free w with
        | some u, some w => some do mkAppM ``Function.comp #[← term C ls u, ← term C ls w]
        | _, _ => none
      | _ => none
    match nice with
    | some k =>
      let g? ← try some <$> k catch _ => pure none
      match g? with
      | some g => if ← isDefEq f g then pure g else pure f
      | none => pure f
    | none => pure f
  | .num n => do mkNumeral (← tyExpr C .real) n
  | .add x y => do mkAppM ``HAdd.hAdd #[← term C ls x, ← term C ls y]
  | .sub x y => do mkAppM ``HSub.hSub #[← term C ls x, ← term C ls y]
  | .mul x y => do mkAppM ``HMul.hMul #[← term C ls x, ← term C ls y]
  | .div x y => do mkAppM ``HDiv.hDiv #[← term C ls x, ← term C ls y]
  | .neg x => do mkAppM ``Neg.neg #[← term C ls x]
  | .abs x => do mkAppM `abs #[← term C ls x]
  | .powNat x n => do mkAppM ``HPow.hPow #[← term C ls x, mkNatLit n]
  | .cases c v r => do
    let c' ← term C ls c
    let v' ← term C ls v
    let r' ← term C ls r
    let ty ← inferType v'
    let u ← getLevel ty
    pure (mkApp5 (Lean.mkConst ``ite [u]) ty c' (mkApp (Lean.mkConst ``Classical.propDecidable) c') v' r')
  | .undef .real => do mkNumeral (← tyExpr C .real) 0
  | .undef .prop => pure (Lean.mkConst ``False)
  | .undef _ => throwError "a value that is not defined, of a type other than the real numbers, is not translated"
  | .eq x y => do equation (← term C ls x) (← term C ls y)
  | .lt x y => do mkAppM ``LT.lt #[← term C ls x, ← term C ls y]
  | .le x y => do mkAppM ``LE.le #[← term C ls x, ← term C ls y]
  | .tt => pure (Lean.mkConst ``True)
  | .not p => do pure (mkNot (← term C ls p))
  | .or p q => do pure (mkOr (← term C ls p) (← term C ls q))
  | .iff p q => do pure (mkIff (← term C ls p) (← term C ls q))
  -- a conjunction: a class that is among its parts is a structure that there is, and the
  -- parts after it are about that structure
  | t@(.and p q) => do
    if (parts t).any (fun x => match x with | .inst _ => true | _ => false) then conj C ls (needsFirst C (parts t).length (parts t))
    else pure (mkAnd (← term C ls p) (← term C ls q))
  -- an implication: a class among its hypotheses is every structure of the class, bound as
  -- an instance for the hypotheses after it and the conclusion
  | .imp p q => do
    if (parts p).any (fun x => match x with | .inst _ => true | _ => false) then hyps C ls (needsFirst C (parts p).length (parts p)) q
    -- (a hypothesis binds no variable of the claim's own: its variables have no letters)
    else do
      let p' ← term { C with names := [] } ls p
      underHyp C ls p' q
  | .all (.kind n) b => do
    if let some e ← builtType C ls n b then return e
    if let some e ← builtDomain C ls n b then return e
    if let some e ← builtProduct C ls n b then return e
    if let some e ← builtOpposite C ls n b then return e
    if let some e ← builtTensor C ls n b then return e
    if let some e ← builtFunctorCat C ls n b then return e
    if let some e ← builtSlice C ls n b then return e
    if let some e ← builtNamed C ls n b then return e
    if let some e ← builtNamedN C ls n b then return e
    withLocalDeclD (typeName C n) (mkSort (Level.succ Level.zero)) fun α => do
      mkForallFVars #[α] (← term { C with bound := (n, α) :: C.bound } (α :: ls) b)
  | .all ty b => do
    if let some e ← structVar C ls ty b true then return e
    -- (a variable of an indexed sort, `∀ f, IsHom f X Y → …`: bound at the type that its
    -- guard names, `∀ f : X ⟶ Y, …`)
    if let .imp p q := b then
      if let some (T, others) ← (do if let some r ← guardType C ls p then pure (some r) else famGuardType C ls p) then
        return ← withVar (C.varName ls.length) T fun v => do
          let body ← if others.isEmpty then term C (v :: ls) q else term C (v :: ls) (.imp (Elab.conjAll others) q)
          mkForallFVars #[v] body
    withVar (C.varName ls.length) (← tyExpr C ty) fun v => do
      mkForallFVars #[v] (← term C (v :: ls) b)
  | .ex (.kind n) b => do
    withLocalDeclD (typeName C n) (mkSort (Level.succ Level.zero)) fun α => do
      let body ← mkLambdaFVars #[α] (← term { C with bound := (n, α) :: C.bound } (α :: ls) b)
      mkAppM ``Exists #[body]
  | .ex ty b => do
    if let some e ← structVar C ls ty b false then return e
    if let some (T, others) ← (do if let some r ← guardType C ls b then pure (some r) else famGuardType C ls b) then
      return ← withVar (C.varName ls.length) T fun v => do
        let body ← mkLambdaFVars #[v] (← term C (v :: ls) (Elab.conjAll others))
        mkAppM ``Exists #[body]
    withVar (C.varName ls.length) (← tyExpr C ty) fun v => do
      let body ← mkLambdaFVars #[v] (← term C (v :: ls) b)
      mkAppM ``Exists #[body]
  | .guard _ e => term C ls e
  | .the ty b => do
    let T ← tyExpr C ty
    let u ← getLevel T
    -- (a type with no instance that says it has an element, a type that the article builds
    -- (`Σ i, ↥(A i)`): it has one where a variable of the claim before the description is one.
    -- `Nonempty` is a proposition, so the description is the same whichever element says it)
    let ne ← try synthInstance (mkApp (Lean.mkConst ``Nonempty [u]) T) catch _ => do
      let mut found : Option Expr := none
      for x in ls do
        if found.isNone then
          if ← isDefEq (← inferType x) T then found := some x
      match found with
      | some x => mkAppM ``Nonempty.intro #[x]
      | none => throwError "a description (`the …`) of an element of {T}, which may be empty"
    withVar (C.varName ls.length) T fun v => do
      let p ← mkLambdaFVars #[v] (← term C (v :: ls) b)
      pure (mkApp3 (Lean.mkConst ``Classical.epsilon [u]) T ne p)
  | .numAt n ty => do
    let T ← tyExpr C ty
    try mkNumeral T n catch _ => throwError "the numeral {n} is not an element of {T}"
  -- a class by itself: there is a structure of it (a property is the property)
  | .inst c => do
    let T ← tyExpr C c
    if ← isProp T then pure T else mkAppM ``Nonempty #[T]
where
  /-- The classes of one type in the order in which Lean can bind them: a class after the
  classes of the same type that it needs (`a symmetric monoidal category`: `MonoidalCategory C`
  before `SymmetricCategory C`). -/
  needsFirst (C : Ctx) : Nat → List Tm → List Tm
    | 0, ps => ps
    | f + 1, ps =>
      let key (x : Tm) : Option (Nat × Ty) := match x with
        | .inst (.tapp (.tcon k) t) => some (k, t)
        -- (a class over another type, `a tensor-linear category over $R$`: of its own type)
        | .inst (.tapp (.tapp (.tcon k) _) t) => some (k, t)
        | _ => none
      let needs (k : Nat) : List Nat := ((C.vocab.tycons[k]?).map (·.needs)).getD []
      let late : Option (Nat × Nat) := (List.range ps.length).findSome? fun i =>
        match (ps[i]? : Option Tm).bind key with
        | some (k, t) =>
          ((List.range ps.length).reverse.find? fun j => j > i &&
            (match (ps[j]? : Option Tm).bind key with
              -- (also after a class that gives one it needs: `a braided cartesian category`,
              -- the monoidal structure of the cartesian one)
              | some (k', t') => t' == t && ((needs k).contains k' ||
                  (needs k).any fun n => (((C.vocab.tycons[k']?).map (·.gives)).getD []).contains n)
              | none => false)).map fun j => (i, j)
        | none => none
      match late with
      | some (i, j) =>
        match (ps[i]? : Option Tm) with
        | some x => needsFirst C f ((ps.take i) ++ (ps.drop (i + 1)).take (j - i) ++ [x] ++ ps.drop (j + 1))
        | none => ps
      | none => ps
  /-- `p₁ → … → q`, a class among the `pᵢ` as an instance binder. -/
  hyps (C : Ctx) (ls : List Expr) : List Tm → Tm → TermElabM Expr
    | [], q => term C ls q
    | .inst c :: ps, q => do
      let T ← tyExpr C c
      withLocalDecl (← mkFreshUserName `inst) .instImplicit T fun i => do
        mkForallFVars #[i] (← hyps C ls ps q)
    | p :: ps, q => do
      let p' ← term { C with names := [] } ls p
      let s ← saveState
      try mkArrow p' (← hyps C ls ps q) catch _ =>
        s.restore
        withLocalDeclD (← mkFreshUserName `h) p' fun h => do
          mkForallFVars #[h] (← hyps { C with hyps := h :: C.hyps } ls ps q)
  /-- `p → q`, with `q` stated as it is; where that fails (a value of `q` needs a proof of
  its condition), with the hypothesis `p` in scope for it (`proofArg`): the statement is the
  same, `∀ h : p, q`, whose `h` is used only by such values. -/
  underHyp (C : Ctx) (ls : List Expr) (p' : Expr) (q : Tm) : TermElabM Expr := do
    let s ← saveState
    try mkArrow p' (← term C ls q) catch _ =>
      s.restore
      withLocalDeclD (← mkFreshUserName `h) p' fun h => do
        mkForallFVars #[h] (← term { C with hyps := h :: C.hyps } ls q)
  /-- `p₁ ∧ … ∧ pₙ`, a class among the `pᵢ` as `∃` a structure. -/
  conj (C : Ctx) (ls : List Expr) : List Tm → TermElabM Expr
    | [] => pure (Lean.mkConst ``True)
    | [.inst c] => term C ls (.inst c)
    | [p] => term C ls p
    | .inst c :: ps => do
      let T ← tyExpr C c
      withLocalDecl (← mkFreshUserName `inst) .instImplicit T fun i => do
        let body ← mkLambdaFVars #[i] (← conj C ls ps)
        mkAppM ``Exists #[body]
    | p :: ps => do pure (mkAnd (← term C ls p) (← conj C ls ps))
  /-- The type that `$G/N$` binds, stated as Mathlib's quotient. The sentence binds a type
  `Q` and a map `π : G → Q`, with the hypothesis that `π` is a surjective homomorphism whose
  kernel is `N`; the kernel is said by a constant that only this notation writes
  (`Vocab.constBuilt`), with a theorem of the model: `IsGroupHom mk ∧ Function.Surjective mk
  ∧ quotKer mk = ↑K` for `mk : G → G ⧸ K`. Where `N` is the set of such a `K`, the statement
  is written for `G ⧸ K` and `mk`, which is what the notation means: the type and the map
  stand for the bound ones, the classes of the type are Mathlib's instances, and the
  hypotheses that the theorem gives are left out. Where `N` is not such a set (no variable
  for a normal subgroup), or Mathlib has no instance of a class, the statement stays about
  every such type and map, which says more. -/
  builtType (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let (cl, rest) := match b with
      | .imp cl r => (parts cl, r)
      | r => ([], r)
    let .all (.fn dom (.tvar n')) inner := rest | return none
    if n' != n then return none
    let (hs, body) := match inner with
      | .imp hp q => (parts hp, q)
      | q => ([], q)
    -- the hypothesis that says the kernel: `∀ t, c π t ↔ N t`; of a quotient by a relation,
    -- the relation of the map: `∀ s t, c π s t ↔ R s t`
    let thmOf : Tm → Codes
      | .all _ (.iff (.app (.app (.constAt i _) (.loc 1)) (.loc 0)) (.app _ (.loc 0))) => C.vocab.constBuilt.getD i []
      | .all _ (.all _ (.iff (.app (.app (.app (.constAt i _) (.loc 2)) (.loc 1)) (.loc 0)) (.app (.app _ (.loc 1)) (.loc 0)))) =>
        C.vocab.constBuilt.getD i []
      | _ => []
    let some k := hs.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    let some (N, two) := (match hs[k]? with
      | some (.all _ (.iff _ (.app N (.loc 0)))) => some (N, false)
      | some (.all _ (.all _ (.iff _ (.app (.app N (.loc 1)) (.loc 0))))) => some (N, true)
      | _ => none) | return none
    let name := thmOf (hs.getD k .tt)
    let domE ← tyExpr C dom
    -- the subset (the relation): a term outside the type, the map and the elements
    let Ne? ← withLocalDeclD `Q (mkSort (Level.succ Level.zero)) fun q => do
      withLocalDeclD `p (← mkArrow domE q) fun p => withLocalDeclD `t domE fun t => withLocalDeclD `u domE fun u => do
        try
          let e ← term { C with names := [], bound := (n, q) :: C.bound } ((if two then [u, t] else [t]) ++ p :: q :: ls) N
          let e ← instantiateMVars e
          if [q, p, t, u].any (fun v => e.containsFVar v.fvarId!) then pure none else pure (some e)
        catch _ => pure none
    let some Ne := Ne? | return none
    -- (the theorems of the constant, in their order: the first that says what this type is)
    for thmName in (name.splitOn 32).filter (!·.isEmpty) do
      let saved ← saveState
      if let some e ← byTheorem C ls n thmName Ne cl hs k body then return some e
      saved.restore
    return none
  /-- The statement by one theorem of a built type (see `builtType`). An argument of the
  theorem that is a proposition and that nothing gives (`h : Equivalence r`, for the
  quotient by a relation that the article defines) is a hypothesis of the statement. -/
  byTheorem (C : Ctx) (ls : List Expr) (n : Nat) (thmName : Codes) (Ne : Expr) (cl hs : List Tm) (k : Nat) (body : Tm) :
      TermElabM (Option Expr) := do
    let thm ← leanConst "the theorem of a built type" thmName
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    let mut conjs : Array Expr := #[]
    let mut cur := stmt
    repeat
      match cur.and? with
      | some (a, r) => conjs := conjs.push a; cur := r
      | none => break
    let some (_, lhs, rhs) := cur.eq? | return none
    unless ← isDefEq rhs Ne do return none
    let mut asked : List Expr := []
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let T ← instantiateMVars (← inferType m)
        if (← isClass? T).isSome then
          let some i ← synthInstance? T | return none
          unless ← isDefEq m i do return none
        else if (← isProp T) && !T.hasMVar then asked := asked ++ [m]
        else return none
    let rec under : List Expr → TermElabM (Option Expr)
      | m :: more => do
        let T ← instantiateMVars (← inferType m)
        withLocalDeclD `h T fun h => do
          m.mvarId!.assign h
          match ← under more with
          | some e => some <$> mkForallFVars #[h] e
          | none => pure none
      | [] => do
        let given ← conjs.mapM (instantiateMVars ·)
        let lhs ← instantiateMVars lhs
        if lhs.hasMVar || given.any (·.hasMVar) || !lhs.isApp then return none
        -- the map of the construction, and its type
        let π := lhs.appArg!
        let .forallE _ _ QT _ ← whnf (← inferType π) | return none
        if QT.hasLooseBVars then return none
        let C' := { C with bound := (n, QT) :: C.bound }
        for c in cl do
          match c with
          | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
          | .tt => pure ()
          | _ => return none
        let ls' := π :: QT :: ls
        let mut keep : List Tm := []
        for (h, j) in hs.zipIdx do
          if j == k then continue
          match h with
          | .inst _ => keep := keep ++ [h]
          | _ =>
            let e ← term { C' with names := [] } ls' h
            unless ← given.anyM (fun cj => isDefEq e cj) do keep := keep ++ [h]
        some <$> hyps C' ls' keep body
    under asked
  /-- Whether a hypothesis of a built type about one of its structures (the inclusion of a
  domain is an embedding, an isometry, a homomorphism; the projections of a product are
  homomorphisms, its topology is the product topology: constants with such a role,
  `Vocab.constIncl`) is what a theorem of the constant says of Lean's type
  (`Vocab.constBuilt`). -/
  inducedByTheorem (C : Ctx) (ls : List Expr) (h : Tm) : TermElabM Bool := do
    let rec head : Tm → Option Nat
      | .app f _ => head f
      | .constAt i _ => some i
      | _ => none
    let some i := head h | return false
    unless [w!"induced", w!"induced carrier", w!"product structure", w!"product category"].contains (C.vocab.constIncl.getD i []) do return false
    let e ← try instantiateMVars (← term { C with names := [] } ls h) catch _ => return false
    for thmName in ((C.vocab.constBuilt.getD i []).splitOn 32).filter (!·.isEmpty) do
      let saved ← saveState
      let ok ← try
          let thm ← leanConst "the theorem of a built type" thmName
          let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
          if ← isDefEq stmt e then
            let mut all := true
            for m in ms do
              unless ← m.mvarId!.isAssigned do
                match ← synthInstance? (← inferType m) with
                | some inst => unless ← isDefEq m inst do all := false
                | none => all := false
            pure all
          else pure false
        catch _ => pure false
      if ok then return true
      saved.restore
    return false
  /-- The type that `$C^{\mathrm{op}}$` binds, stated as Mathlib's opposite category `Cᵒᵖ`. The
  reading binds a type `O` with the class of an opposite of `C` and the statement of the role
  `opposite` at `[O, C]` that it is one (`Doc.newOpposite`), with a theorem of the model
  (`Vocab.constBuilt`, `uop_built`) that says it of `Cᵒᵖ`. The statement is written for `Cᵒᵖ`:
  its classes are Mathlib's instances, and the hypothesis, which is the theorem, is left out. -/
  builtOpposite (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let thmOf : Tm → Codes
      | .constAt i [.tvar n', _] => if n' == n && C.vocab.constIncl.getD i [] == w!"opposite" then C.vocab.constBuilt.getD i [] else []
      | _ => []
    let some k := ps.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    let some (.constAt _ [_, tc]) := ps[k]? | return none
    let OT? ← try
        pure (some (← mkAppM `Opposite #[← tyExpr C tc]))
      catch _ => pure none
    let some OT := OT? | return none
    let thm ← leanConst "the theorem of a built type" (thmOf (ps.getD k .tt))
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    let C' := { C with bound := (n, OT) :: C.bound }
    let ls' := OT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Mathlib's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        | _ => keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    some <$> hyps C' ls' keep body
  /-- The type that `$M\otimes_R N$` binds, stated as Mathlib's tensor product `M ⊗[R] N`. The
  reading binds a type `T` with the structures of a module over `R`, the class of the tensor
  products at `R`, `M`, `N` (linear maps to and from `M ⊗[R] N`) and the statement of the role
  `tensor` at `[T, R, M, N]` that it is one (`Doc.newTensor`: the maps are inverse to each other),
  with a theorem of the model (`Vocab.constBuilt`, `MNtensor_built`) that says it of `M ⊗[R] N`.
  The statement is written for `M ⊗[R] N`: its classes are Mathlib's instances, and the
  hypothesis, which is the theorem, is left out; so are the statements of the roles `tensor
  algebra`, `tensor base change` and `tensor tower` (`MNalgTensor_built`, `MNbaseChange_built`,
  `TNtowerTensor_built`), where the type is also an algebra or a module over the first factor or
  over an algebra that acts on it (Mathlib's instances on `A ⊗[R] B`, `TensorProduct.leftModule`). -/
  builtTensor (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let thmOf : Tm → Codes
      | .constAt i [.tvar n', _, _, _] => if n' == n && C.vocab.constIncl.getD i [] == w!"tensor" then C.vocab.constBuilt.getD i [] else []
      | _ => []
    let some k := ps.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    let some (.constAt _ [_, tr, tm, tn]) := ps[k]? | return none
    let TT? ← try
        -- (with its classes after the three types, which `mkAppM` would leave out)
        pure (some (← mkAppOptM `TensorProduct #[some (← tyExpr C tr), none, some (← tyExpr C tm), some (← tyExpr C tn),
          none, none, none, none]))
      catch _ => pure none
    let some TT := TT? | return none
    let thm ← leanConst "the theorem of a built type" (thmOf (ps.getD k .tt))
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    let C' := { C with bound := (n, TT) :: C.bound }
    let ls' := TT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Mathlib's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        | .constAt i (.tvar n' :: _) =>
          -- (the statements of the roles `tensor algebra` and `tensor base change`
          -- (`Doc.newTensor`): what a theorem of the model says of Mathlib's type, left out)
          let role := C.vocab.constIncl.getD i []
          let th := C.vocab.constBuilt.getD i []
          if n' == n && (role == w!"tensor algebra" || role == w!"tensor base change" || role == w!"tensor tower") && !th.isEmpty then
            let thm' ← leanConst "the theorem of a built type" th
            let (ms', _, stmt') ← forallMetaTelescope (← inferType thm')
            unless ← isDefEq (← term { C' with names := [] } ls' h) stmt' do return none
            for m in ms' do
              unless ← m.mvarId!.isAssigned do
                let some i ← synthInstance? (← inferType m) | return none
                unless ← isDefEq m i do return none
          else keep := keep ++ [h]
        | _ => keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    some <$> hyps C' ls' keep body
  /-- The type that `$\mathrm{Fun}(D,E)$` binds, stated as Mathlib's category of functors `D ⥤ E`
  (`Leanify.Types.UFunctorOf D E`). The reading binds a type `O` with the class of a category of
  the functors from `D` to `E` and the statement of the role `functor category` at `[O, D, E]`
  that it is one (`Doc.newFunctorCat`), with a theorem of the model (`Vocab.constBuilt`,
  `vzfuncat_built`) that says it of `D ⥤ E`. The statement is written for `D ⥤ E`: its classes
  are Mathlib's instances, and the hypothesis, which is the theorem, is left out. -/
  builtFunctorCat (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let thmOf : Tm → Codes
      | .constAt i [.tvar n', _, _] => if n' == n && C.vocab.constIncl.getD i [] == w!"functor category" then C.vocab.constBuilt.getD i [] else []
      | _ => []
    let some k := ps.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    let some (.constAt _ [_, td, te]) := ps[k]? | return none
    -- (with the classes of the two categories, which follow them: `atTypes`)
    let FT? ← try
        pure (some (← atTypes m!"the category of functors" (← mkConstWithFreshMVarLevels `Leanify.Types.UFunctorOf) [← tyExpr C td, ← tyExpr C te]))
      catch _ => pure none
    let some FT := FT? | return none
    let thm ← leanConst "the theorem of a built type" (thmOf (ps.getD k .tt))
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    let C' := { C with bound := (n, FT) :: C.bound }
    let ls' := FT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Mathlib's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        | _ => keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    some <$> hyps C' ls' keep body
  /-- The type that `$C/X$` binds, stated as Mathlib's slice category `Over X` (and `$X/C$` as
  `Under X`). The reading binds a type `O` with the class of a slice category of `C` (a base and
  functors to and from `Over base`) and the statement of the role `over` at `[O, C]` that it is the
  one over `X` (`Doc.newSlice`), with a theorem of the model (`Vocab.constBuilt`, `oyover_built`)
  that says it of `Over X`. The statement is written for `Over X`: its classes are Mathlib's
  instances (where the base is `X` and the functors are identities), and the hypothesis, which is
  the theorem, is left out. -/
  builtSlice (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let roleOf : Tm → Codes
      | .app (.constAt i [.tvar n', _]) _ => if n' == n then C.vocab.constIncl.getD i [] else []
      | _ => []
    let isSlice (h : Tm) : Bool := roleOf h == w!"over" || roleOf h == w!"under"
    let some k := ps.findIdx? isSlice | return none
    let some (.app (.constAt i _) x) := ps[k]? | return none
    let thmName := C.vocab.constBuilt.getD i []
    if thmName.isEmpty then return none
    let lean : Name := if roleOf (ps.getD k .tt) == w!"over" then `CategoryTheory.Over else `CategoryTheory.Under
    -- (the base: a term of the scope outside the type)
    let OT? ← withLocalDeclD `O (mkSort (Level.succ Level.zero)) fun q => do
      try
        let e ← instantiateMVars (← term { C with names := [] } (q :: ls) x)
        if e.containsFVar q.fvarId! then return none
        pure (some (← mkAppM lean #[e]))
      catch _ => pure none
    let some OT := OT? | return none
    let thm ← leanConst "the theorem of a built type" thmName
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    let C' := { C with bound := (n, OT) :: C.bound }
    let ls' := OT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Mathlib's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        | _ => keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    some <$> hyps C' ls' keep body
  /-- The type that `$\mathrm{N}(C)$` (or `$\mathrm{N}(X)$`) binds by a role `built:N` of the
  vocabulary, stated as Mathlib's type (`Arrow C`, `Subobject X`). The reading binds a type `B` with the
  class of the role (functors to and from Mathlib's type) and the statement of the role at `[B, C]`
  (applied to the object `X`, where the role takes one) that it is that type (`Doc.newBuilt`), with a
  theorem of the model (`Vocab.constBuilt`, `oxarrow_built`) that says it of Mathlib's type. The
  theorem's statement names Mathlib's type as its first argument, the category as its second and the
  object (where the role takes one) as its last: the translator unifies these with the translation of
  the category (or the object), and the claim is written for that type: its classes are Mathlib's
  instances, and the hypothesis, which is the theorem, is left out. -/
  builtNamed (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let roleOf : Tm → Codes
      | .app (.constAt i [.tvar n', _]) _ => if n' == n then C.vocab.constIncl.getD i [] else []
      | .constAt i [.tvar n', _] => if n' == n then C.vocab.constIncl.getD i [] else []
      | _ => []
    let isBuilt (h : Tm) : Bool := (w!"built:").isPrefixOf (roleOf h)
    let some k := ps.findIdx? isBuilt | return none
    let some (i, c, x?) := (match ps[k]? with
      | some (.app (.constAt i [_, c]) x) => some (i, c, some x)
      | some (.constAt i [_, c]) => some (i, c, none)
      | _ => none) | return none
    let thmName := C.vocab.constBuilt.getD i []
    if thmName.isEmpty then return none
    let thm ← leanConst "the theorem of a built type" thmName
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    -- (the explicit argument of Mathlib's type: the object, a term of the scope outside the type; or
    -- the category)
    let e? ← withLocalDeclD `O (mkSort (Level.succ Level.zero)) fun q => do
      try
        let e ← match x? with
          | some x => do instantiateMVars (← term { C with names := [] } (q :: ls) x)
          | none => do instantiateMVars (← tyExpr { C with names := [] } c)
        if e.containsFVar q.fvarId! then return none
        pure (some e)
      catch _ => pure none
    let some e := e? | return none
    -- (Mathlib's type: the first argument of the theorem's statement, at that argument, which is the
    -- statement's last argument (the object) or its second (the category))
    unless stmt.getAppNumArgs ≥ 2 do return none
    unless ← isDefEq (if x?.isSome then stmt.appArg! else stmt.getArg! 1) e do return none
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        if (← isClass? (← inferType m)).isSome then
          if let some i ← synthInstance? (← inferType m) then
            unless ← isDefEq m i do return none
    let OT ← instantiateMVars (stmt.getArg! 0)
    if OT.hasMVar then return none
    let C' := { C with bound := (n, OT) :: C.bound }
    let ls' := OT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Mathlib's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        | _ => keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    some <$> hyps C' ls' keep body
  /-- `builtNamed`, of a type that is built from several types, or from objects of sorts of them
  (`Comma F G`): the statement of the role is at `[B, C_1, …, C_n]` and applied to the objects
  (`Doc.newBuiltN`), and the theorem's statement names Mathlib's type, the types `C_i` and, last, the
  objects. The translator unifies all of them with the translations of those of the formula. -/
  builtNamedN (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let rec headOf : Tm → List Tm → Option (Nat × List Ty × List Tm)
      | .app f x, xs => headOf f (x :: xs)
      | .constAt i (.tvar n' :: ts), xs =>
        if n' == n && (w!"built:").isPrefixOf (C.vocab.constIncl.getD i []) then some (i, ts, xs) else none
      | _, _ => none
    let some k := ps.findIdx? (fun h => (headOf h []).isSome) | return none
    let some (i, cs, xs) := headOf (ps.getD k .tt) [] | return none
    let thmName := C.vocab.constBuilt.getD i []
    if thmName.isEmpty then return none
    let thm ← leanConst "the theorem of a built type" thmName
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    -- (the types and the objects: terms of the scope outside the type)
    let es? ← withLocalDeclD `O (mkSort (Level.succ Level.zero)) fun q => do
      try
        let es ← cs.mapM fun c => do instantiateMVars (← tyExpr { C with names := [] } c)
        let os ← xs.mapM fun x => do instantiateMVars (← term { C with names := [] } (q :: ls) x)
        if (es ++ os).any fun e => e.containsFVar q.fvarId! then return none
        pure (some (es, os))
      catch _ => pure none
    let some (es, os) := es? | return none
    let args := stmt.getAppArgs
    unless args.size ≥ 1 + es.length + os.length do return none
    for (e, j) in es.zipIdx do
      unless ← isDefEq args[1 + j]! e do return none
    for (e, j) in os.zipIdx do
      unless ← isDefEq args[args.size - os.length + j]! e do return none
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        if (← isClass? (← inferType m)).isSome then
          if let some i ← synthInstance? (← inferType m) then
            unless ← isDefEq m i do return none
    let OT ← instantiateMVars args[0]!
    if OT.hasMVar then return none
    let C' := { C with bound := (n, OT) :: C.bound }
    let ls' := OT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Mathlib's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        | _ => keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    some <$> hyps C' ls' keep body
  /-- The type that `$X\times Y$` binds, stated as Lean's product. The reading binds a type
  `P` with the class of two projections and a pairing at the two types, and the hypothesis
  that the three make it the product, said by a constant that only this reading writes
  (`Vocab.constBuilt`), with a theorem of the model: `IsProductOf fstOf sndOf pairOf` for
  `α × β`. The statement is written for `X × Y`: the class is Lean's instance, and the
  hypothesis, which is the theorem, is left out. -/
  builtProduct (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let thmOf : Tm → Codes
      | .app (.app (.app (.constAt i _) _) _) _ =>
        if C.vocab.constIncl.getD i [] == w!"product" then C.vocab.constBuilt.getD i [] else []
      | _ => []
    let some k := ps.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    -- the two types, from the class of the type
    let some (ta, tb) := ps.findSome? (fun h => match h with
      | .inst t => (match t.conApp with
        | some (_, [a, b, .tvar n']) => if n' == n then some (a, b) else none
        | _ => none)
      | _ => none) | return none
    let QT? ← try
        pure (some (← mkAppM ``Prod #[← tyExpr C ta, ← tyExpr C tb]))
      catch _ => pure none
    let some QT := QT? | return none
    let thm ← leanConst "the theorem of a built type" (thmOf (ps.getD k .tt))
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    let C' := { C with bound := (n, QT) :: C.bound }
    let ls' := QT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Lean's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        -- (what the reading says of a structure of the type, that it is the one from the
        -- types it is built from: a theorem about Lean's type, left out)
        | _ => unless ← inducedByTheorem C' ls' h do keep := keep ++ [h]
    for m in ms do
      unless ← m.mvarId!.isAssigned do return none
    some <$> hyps C' ls' keep body
  /-- The type that a set as a domain binds, stated as Lean's subtype. The sentence binds a
  type `S` with the class of an inclusion into the type of the objects and the hypothesis
  that this inclusion is injective with the elements of the set `A` as its values, said by
  a constant that only this reading writes (`Vocab.constBuilt`), with a theorem of the
  model: `IsDomainOf inclOf A` for the subtype `↥A`. The statement is written for `↥A`,
  whose inclusion is `Subtype.val`: the class is Lean's instance, and the hypothesis, which
  is the theorem, is left out. -/
  builtDomain (C : Ctx) (ls : List Expr) (n : Nat) (b : Tm) : TermElabM (Option Expr) := do
    let .imp cl body := b | return none
    let ps := parts cl
    let thmOf : Tm → Codes
      | .app (.app (.constAt i _) _) _ =>
        -- (and the disjoint union of a family of subsets, `Doc.newSigma`: the statement of the
        -- role `sigma`, of its map into the type of the elements and the family, stated as
        -- Mathlib's `Σ i, ↥(A i)`, the domain of that map in the theorem)
        if [w!"domain", w!"sigma"].contains (C.vocab.constIncl.getD i []) then C.vocab.constBuilt.getD i [] else []
      | _ => []
    let some k := ps.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    let some (.app _ N) := ps[k]? | return none
    let name := thmOf (ps.getD k .tt)
    -- the set: a term outside the type
    let Ne? ← withLocalDeclD `Q (mkSort (Level.succ Level.zero)) fun q => do
      try
        let e ← term { C with names := [], bound := (n, q) :: C.bound } (q :: ls) N
        let e ← instantiateMVars e
        if e.containsFVar q.fvarId! then pure none else pure (some e)
      catch _ => pure none
    let some Ne := Ne? | return none
    let thm ← leanConst "the theorem of a built type" name
    let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
    unless stmt.isApp && stmt.appFn!.isApp do return none
    unless ← isDefEq stmt.appArg! Ne do return none
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let some i ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m i do return none
    let stmt ← instantiateMVars stmt
    if stmt.hasMVar then return none
    -- the inclusion of Lean's type, and that type
    let ι := stmt.appFn!.appArg!
    let .forallE _ QT _ _ ← whnf (← inferType ι) | return none
    -- (of the set of a structure, `↑H` for a subgroup `H`: the structure as a type, `↥H`,
    -- which is the same type by definition and has Mathlib's instances)
    let QT ← if Ne.isAppOf `SetLike.coe && Ne.getAppNumArgs == 4 then
        (do
          let .app _ β ← whnfR (← inferType Ne) | pure QT
          let p ← withLocalDeclD `x β fun x => do mkLambdaFVars #[x] (← mkAppM ``Membership.mem #[Ne.appArg!, x])
          mkAppM ``Subtype #[p])
      else pure QT
    let C' := { C with bound := (n, QT) :: C.bound }
    let ls' := QT :: ls
    let mut keep : List Tm := []
    for (h, j) in ps.zipIdx do
      if j == k then
        -- (the hypothesis is what the theorem says of Lean's type)
        unless ← isDefEq (← term { C' with names := [] } ls' h) stmt do return none
      else
        match h with
        | .inst t => unless (← synthInstance? (← tyExpr C' t)).isSome do return none
        | .tt => pure ()
        -- (what the reading says of a structure of the type, that it is the one from the
        -- types it is built from: a theorem about Lean's type, left out)
        | _ => unless ← inducedByTheorem C' ls' h do keep := keep ++ [h]
    some <$> hyps C' ls' keep body
  /-- A variable for a subset that has a structure, stated as the structure. `∀ H : Set G,
  IsSubgroup H → φ H` is written `∀ H : Subgroup G, φ ↑H`, and `∀ N : Set G, IsNormalIn
  Set.univ N → φ N` is written `∀ (N : Subgroup G) [N.Normal], φ ↑N`; with `∃` and `∧` in
  the same way. The hypothesis is one that the vocabulary names a theorem for
  (`Vocab.constStruct`): `IsSubgroup H ↔ ∃ K : Subgroup G, ↑K = H`. With it the two
  statements are equivalent by logic alone. The rule applies where the theorem does: an
  ideal of a ring that is not commutative stays a set, since the theorem is about
  commutative rings. `all`: the variable is bound by `∀`, and `b` is an implication; else
  by `∃`, and `b` is a conjunction. -/
  -- Hypotheses on the variable `loc 0` that hold the guards of an indexed sort (constants
  -- with the roles `guard` and `guard2`, the source and the target of a morphism; or one
  -- constant with the role `guard1`, the object of a structure chosen on it): the Lean type
  -- that they name for the variable (`X ⟶ Y`, `MonObj X`: the Lean meaning of the guard at
  -- the indices), and the other hypotheses.
  guardType (C : Ctx) (ls : List Expr) (p : Tm) : TermElabM (Option (Expr × List Tm)) := do
    let ps := parts p
    let isGuard (role : Codes) (t : Tm) : Option (Nat × List Ty × Tm) := match t with
      | .app (.app (.constAt i tys) (.loc 0)) a =>
        if C.vocab.constIncl.getD i [] == role && Tm.shift 1 0 (Tm.subst (.num 0) 0 a) == a then
          some (i, tys, Tm.subst (.num 0) 0 a)
        else none
      | _ => none
    -- (a sort indexed by one object, a structure chosen on it: the guard of role `guard1`, and the
    -- type that it names for the variable, `μ : MonObj X`)
    let some g1 := ps.find? (fun t => (isGuard w!"guard" t).isSome) | do
      -- (the guard may stand applied to the variable, `(fun s => guard s X) μ`: a noun of the
      -- article read after another binder)
      let some g := ps.find? (fun t => (isGuard w!"guard1" (betaNorm t)).isSome) | return none
      let some (i, tys, x) := isGuard w!"guard1" (betaNorm g) | return none
      let c ← leanConst s!"the sort of its constant {i}" (C.vocab.constLean.getD i [])
      let fam ← atTypes m!"{c}" c (← tys.mapM fun t => tyExpr C t)
      let T ← whnfR (← applyArg fam (← term C ls x))
      return some (T, ps.filter (fun t => t != g))
    let some g2 := ps.find? (fun t => (isGuard w!"guard2" t).isSome)
      | throwError "a morphism is bound with its source and without its target"
    let some (i, tys, x) := isGuard w!"guard" g1 | return none
    let some (_, _, y) := isGuard w!"guard2" g2 | return none
    let c ← leanConst s!"the sort of its constant {i}" (C.vocab.constLean.getD i [])
    let fam ← atTypes m!"{c}" c (← tys.mapM fun t => tyExpr C t)
    let T ← applyArg (← applyArg fam (← term C ls x)) (← term C ls y)
    let T ← whnfR T
    pure (some (T, ps.filter (fun t => t != g1 && t != g2)))
  -- A family of morphisms of an indexed sort, `∀ f, (∀ i, IsHom (f i) X (Y i)) → …` (a hypothesis
  -- on the variable `loc 0` that holds, under a binder of the indices, the two guards of the
  -- family at the index, with ends that may name the index but not the family): the Lean type
  -- that they name for the variable, `(i : I) → (X ⟶ Y i)`, and the other hypotheses.
  famGuardType (C : Ctx) (ls : List Expr) (p : Tm) : TermElabM (Option (Expr × List Tm)) := do
    let ps := parts p
    let isGuard (role : Codes) (t : Tm) : Option (Nat × List Ty × Tm) := match t with
      | .app (.app (.constAt i tys) (.app (.loc 1) (.loc 0))) a =>
        let a' := Tm.subst (.num 0) 1 a
        if C.vocab.constIncl.getD i [] == role && Tm.shift 1 1 a' == a then some (i, tys, a') else none
      | _ => none
    let fam (t : Tm) : Option (Ty × Nat × List Ty × Tm × Tm) := match t with
      | .all ity b =>
        let qs := parts b
        match qs.findSome? (isGuard w!"guard"), qs.findSome? (isGuard w!"guard2") with
        | some (i, tys, x), some (_, _, y) => if qs.length == 2 then some (ity, i, tys, x, y) else none
        | _, _ => none
      | _ => none
    let some g := ps.find? (fun t => (fam t).isSome) | return none
    let some (ity, i, tys, x, y) := fam g | return none
    let c ← leanConst s!"the sort of its constant {i}" (C.vocab.constLean.getD i [])
    let hom ← atTypes m!"{c}" c (← tys.mapM fun t => tyExpr C t)
    let T ← withLocalDeclD `i (← tyExpr C ity) fun iv => do
      let T ← applyArg (← applyArg hom (← term C (iv :: ls) x)) (← term C (iv :: ls) y)
      mkForallFVars #[iv] (← whnfR T)
    pure (some (T, ps.filter (fun t => t != g)))
  structVar (C : Ctx) (ls : List Expr) (ty : Ty) (b : Tm) (all : Bool) : TermElabM (Option Expr) := do
    -- (a set, or a relation: `Equivalence r` is a `Setoid`)
    match ty with
    | .fn _ .prop | .fn _ (.fn _ .prop) => pure ()
    | _ => return none
    let (ps, q) ← match all, b with
      | true, .imp p q => pure (parts p, q)
      | false, t => pure (parts t, Tm.tt)
      | _, _ => return none
    let thmOf : Tm → Codes
      | .app (.constAt i _) (.loc 0) => C.vocab.constStruct.getD i []
      | .app (.app (.constAt i _) _) (.loc 0) => C.vocab.constStruct.getD i []
      | _ => []
    let some k := ps.findIdx? (fun h => !(thmOf h).isEmpty) | return none
    let some h := ps[k]? | return none
    let rest := ps.take k ++ ps.drop (k + 1)
    let name := C.varName ls.length
    let S ← tyExpr C ty
    -- what the theorem says of this hypothesis: the structure, what is asked of it, and
    -- its set
    let found ← withLocalDeclD name S fun H => do
      let hyp ← term { C with names := [] } (H :: ls) h
      let thm ← leanConst "the theorem of a structure" (thmOf h)
      let (ms, _, stmt) ← forallMetaTelescope (← inferType thm)
      let some (lhs, rhs) := stmt.iff? | return none
      unless ← isDefEq lhs hyp do return none
      for m in ms do
        unless ← m.mvarId!.isAssigned do
          let some i ← synthInstance? (← inferType m) | return none
          unless ← isDefEq m i do return none
      let rhs ← instantiateMVars rhs
      if rhs.hasMVar || !rhs.isAppOfArity ``Exists 2 then return none
      let St := rhs.appFn!.appArg!
      let body := (rhs.appArg!.beta #[.bvar 0])
      -- `P K ∧ ↑K = H` or `↑K = H`, with the structure as the bound variable `0`
      let (asked, eqn) := match body.and? with
        | some (p, e) => (some p, e)
        | none => (none, body)
      let some (_, coe, H') := eqn.eq? | return none
      if H' != H || St.containsFVar H.fvarId! || coe.containsFVar H.fvarId! then return none
      if let some p := asked then if p.containsFVar H.fvarId! then return none
      pure (some (St, asked, coe))
    let some (St, asked, coe) := found | return none
    withLocalDeclD name St fun K => do
      let coe := coe.instantiate1 K
      let inner (C : Ctx) : TermElabM Expr :=
        if all then hyps C (coe :: ls) rest q else conj C (coe :: ls) rest
      match asked with
      | none =>
        let e ← inner C
        if all then some <$> mkForallFVars #[K] e else some <$> mkAppM ``Exists #[← mkLambdaFVars #[K] e]
      | some p =>
        let p := p.instantiate1 K
        -- (what is asked of the structure is a class of Mathlib, `N.Normal`: an instance
        -- for what follows)
        let cls ← isClass? p
        withLocalDecl (← mkFreshUserName `inst) (if cls.isSome then .instImplicit else .default) p fun i => do
          let e ← inner C
          if all then some <$> mkForallFVars #[K, i] e
          else if e.containsFVar i.fvarId! then
            some <$> mkAppM ``Exists #[← mkLambdaFVars #[K] (← mkAppM ``Exists #[← mkLambdaFVars #[i] e])]
          else some <$> mkAppM ``Exists #[← mkLambdaFVars #[K] (mkAnd p e)]

/-- The Lean statement of a closed core proposition: what `term` writes, checked by Lean
to be a well-typed proposition. -/
def statement (C : Ctx) (t : Tm) : TermElabM Expr := do
  let e ← term C [] (betaNorm t)
  let e ← instantiateMVars e
  if e.hasMVar then throwError "the statement has a part that Lean could not fill in: {e}"
  Meta.check e
  unless ← isProp e do throwError "the statement is not a proposition: {e}"
  pure e

/-- The classes that a definition about types of the article is stated with: those the
types were first bound with. -/
def registered (C : Ctx) (n : Nat) : List Ty := ((C.tyVars[n]?).map (·.2)).getD []

/-- The Lean value and type of an article's definition. A definition about types of the
article takes them, and the classes they were bound with, as its first arguments:
`fun {G : Type} [Group G] (g : G) => ∀ h, g * h = h * g`. A type that no argument of the
definition names is written out where the definition is used (a notion of the type itself,
`fun (R : Type) [Ring R] => ∀ x : R, x ^ 2 = x`: `boolean R`). -/
partial def definition (C : Ctx) (v : Tm) : TermElabM (Expr × Expr × List Nat) := do
  let ns := v.freeTvarsVia (C.globs.toList.map (·.2))
  let e ← types C ns
  if e.hasMVar then throwError "the definition has a part that Lean could not fill in: {e}"
  Meta.check e
  pure (e, ← instantiateMVars (← inferType e), ns)
where
  /-- The types of the arguments of the definition. -/
  argTys : Tm → List Ty
    | .lam ty _ b => ty :: argTys b
    | _ => []
  types (C : Ctx) : List Nat → TermElabM Expr
    | [] => do instantiateMVars (← fn C [] (betaNorm v))
    | n :: more =>
      let named := (argTys (betaNorm v)).any fun t => t.tvars.contains n
      withLocalDecl (typeName C n) (if named then .implicit else .default) (mkSort (Level.succ Level.zero)) fun α => do
        let C := { C with bound := (n, α) :: C.bound }
        mkLambdaFVars #[α] (← classes C more (registered C n))
  /-- The value as a function of its arguments (a notion is a predicate `G → Prop`, not the
  set of its objects). -/
  fn (C : Ctx) (ls : List Expr) : Tm → TermElabM Expr
    | .lam ty _ b => do
      match ty with
      | .kind _ => term C ls (.lam ty .tt b)
      | _ =>
        withVar (C.varName ls.length) (← tyExpr C ty) fun x => do
          mkLambdaFVars #[x] (← fn C (x :: ls) b)
    | t => term C ls t
  classes (C : Ctx) (more : List Nat) : List Ty → TermElabM Expr
    | [] => types C more
    | c :: cs => do
      withLocalDecl (← mkFreshUserName `inst) .instImplicit (← tyExpr C c) fun i => do
        mkLambdaFVars #[i] (← classes C more cs)

/-- A core proposition about types of the article that it does not bind (the condition
under which a definition is well defined): said of every such type with the classes it
was bound with. -/
def closed (C : Ctx) (t : Tm) : Tm :=
  (t.freeTvarsVia (C.globs.toList.map (·.2))).foldr (fun n acc =>
    Tm.all (.kind n) (Tm.mkImp ((registered C n).foldr (fun c a => Tm.mkAnd (.inst c) a) .tt) (Tm.shift 1 0 acc))) t

/-- The article compiled again here (the literal `Foo.doc` is certified by `Foo.compiled`). -/
def articleDoc (ns : Name) (rel : String) : Command.CommandElabM (Vocab × Doc) := do
  let path ← Command.liftCoreM (resolvePath rel)
  let lines ← readLines path
  let V ← Command.liftCoreM <| articleVocab ns
  match compileArticle V lines with
  | some d => pure (V, d)
  | none => throwError "the article could not be compiled"

/-- The definitions and claims of an article as the translator states them:
`Foo.Stated.NAME` for every definition, `Foo.Stated.claimK` and `Foo.Stated.meaningfulK` for
every claim, and `Foo.Stated.wellDefinedI` for every definition. With `only typed`, the
claims about types that the article binds alone (the others are stated by
`#leanify_semantics`, with their kernel-checked tie). Each statement is shown. -/
syntax (name := leanifyStatements) "#leanify_statements " ident str : command

open Command in
@[command_elab leanifyStatements] def elabLeanifyStatements : CommandElab := fun stx => do
  let ns := stx[1].getId
  let some rel := stx[2].isStrLit? | throwUnsupportedSyntax
  let (V, d) ← articleDoc ns rel
  let st := ns ++ `Stated
  let mut C : Ctx := { vocab := V, tyVars := d.tyVars }
  let add (name : Name) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl <| Declaration.defnDecl
      { name, levelParams := [], type, value,
        hints := ReducibilityHints.regular 0, safety := DefinitionSafety.safe }
  let prop := mkSort Level.zero
  for i in [0:d.values.length] do
    let v := d.values[i]!
    let name := st ++ Name.mkSimple (defName d i)
    let (val, ty, tvs) ← try liftTermElabM <| definition C v catch e =>
      throwError "the definition {defName d i} is not stated: {e.toMessageData}\nits term: {showTm v}"
    add name ty val
    C := { C with globs := C.globs.push (Lean.mkConst name, tvs) }
    let wd ← try liftTermElabM <| statement C (closed C v.defined) catch e =>
      throwError "the condition under which {defName d i} is well defined is not stated: {e.toMessageData}"
    add (st ++ Name.mkSimple s!"wellDefined{i}") prop wd
    logInfo m!"{defName d i} : {ty} :=\n  {val}"
  for k in [0:d.claims.length] do
    let c := d.claims[k]!
    -- (the claim with the letters of the article for the variables it binds first)
    let shift := (c.body.freeTvarsVia (C.globs.toList.map (·.2))).length
    let Cn : Ctx := { C with names := claimNames C shift c.vars, avoid := (d.claims.flatMap fun cl => cl.vars.filterMap letterName).eraseDups }
    let (pd, pc) ← try liftTermElabM do
        pure (← statement C (closed C c.body.defined), ← statement Cn (closed C c.body))
      catch e => throwError "claim {k} is not stated: {e.toMessageData}\nits term: {showTm c.body}"
    add (st ++ Name.mkSimple s!"meaningful{k}") prop pd
    add (st ++ Name.mkSimple s!"claim{k}") prop pc
    logInfo m!"claim {k}: {pc}"

end Leanify.Translate
