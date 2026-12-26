import Leanify.Doc

/-! # Formal readings

Renders compiled terms as explicit mathematics: quantifiers, domains and
definedness guards are written out. This rendering is for reading only; it is
not part of any certificate. -/
namespace Leanify

def Ty.tex : Ty → String
  | .real => "\\mathbb{R}"
  | .prop => "\\mathrm{Prop}"
  | .fn a b => (match a with | .fn .. => "(" ++ a.tex ++ ")" | _ => a.tex) ++ "\\to " ++ b.tex
  | .base k => s!"\\mathsf\{T}_\{{k}}"
  | .tvar n => s!"\\mathsf\{V}_\{{n}}"
  | .kind _ => "\\mathrm{Type}"
  | .par j => s!"\\alpha_\{{j}}"
  | .tcon c => s!"\\mathsf\{C}_\{{c}}"
  | .tapp f a => f.tex ++ "(" ++ a.tex ++ ")"

def varNames : List String := ["x", "y", "z", "s", "t", "a", "b", "p", "q", "w", "k", "m"] ++
  (List.range 40).map fun i => s!"v_\{{i + 1}}"

def FnProp.word : FnProp → String
  | .convex => "convex" | .strictConvex => "strictly\\ convex" | .strictConcave => "strictly\\ concave"
  | .strictAnti => "strictly\\ decreasing" | .monotone => "nondecreasing" | .antitone => "nonincreasing"
  | .bounded => "bounded" | .nonneg => "nonnegative" | .pos => "positive"
  | .differentiable => "differentiable" | .contDiff => "C^1" | .injective => "injective"
  | .lowerSemicont => "lsc" | .upperSemicont => "usc" | .lipschitz => "Lipschitz"

def SetProp.word : SetProp → String
  | .closed => "closed" | .isOpen => "open" | .bounded => "bounded" | .connected => "connected"

def Prim.tex : Prim → String
  | .rpow => "\\operatorname{pow}" | .min => "\\min" | .max => "\\max"
  | .hasDerivWithin => "\\operatorname{HasDeriv}"
  | .intervalIntegral => "\\int" | .intervalIntegrable => "\\operatorname{Int}"
  | .integralOn => "\\int" | .integrableOn => "\\operatorname{Int}"
  | .ae => "\\operatorname{a.e.}"
  | .compact2 => "\\operatorname{compact}" | .convex2 => "\\operatorname{convex}"
  | .symm2 => "\\operatorname{symmetric}" | .continuousOn => "\\operatorname{continuous}"
  | .concaveOn => "\\operatorname{concave}" | .strictMonoOn => "\\operatorname{strictly\\ increasing}"
  | .fnProp k => "\\operatorname{" ++ k.word ++ "}"
  | .setProp k => "\\operatorname{" ++ k.word ++ "}"
  | .realFn k => match k with
    | .exp => "\\exp" | .log => "\\log" | .sin => "\\sin" | .cos => "\\cos" | .tan => "\\tan"
  | .pi => "\\pi"
  | .isInt => "\\mathbb{Z}" | .isNat => "\\mathbb{N}"
  | .floor => "\\operatorname{floor}" | .ceil => "\\operatorname{ceil}"
  | .finSum => "\\sum" | .finProd => "\\prod" | .series => "\\sum"
  | .sumOn => "\\sum" | .prodOn => "\\prod"
  | .seriesConv => "\\operatorname{converges}" | .limAt | .limTop => "\\lim"
  | .limAtConv | .limTopConv => "\\operatorname{exists}"
  | .factorial => "\\operatorname{factorial}" | .binom => "\\binom" | .zpow => "\\operatorname{pow}"
  | .smoothN _ => "\\operatorname{smooth}" | .compactSuppIn _ => "\\operatorname{compactSupportIn}"
  | .supportIn _ => "\\operatorname{supportIn}" | .isCompactN _ => "\\operatorname{compact}"
  | .l2NormN _ => "\\operatorname{L2norm}" | .supNormN _ => "\\operatorname{supnorm}"
  | .integralN _ => "\\operatorname{integral}" | .partialMulti _ => "\\operatorname{partials}"
  | .cardIs => "\\operatorname{card}"
  | .finiteN _ => "\\operatorname{finite}"

/-- The body of a function applied argument by argument through the guards of its domains,
after the arguments (`(b\mapsto x(b)-x(b-1))(s)` is read as `x(s)-x(s-1)`). -/
def Tm.bodyAtArgs (t : Tm) : Option Tm :=
  let rec spine : Nat → Tm → Nat → Option (Tm × Nat)
    | 0, _, _ => none
    | k + 1, .app g _, n => spine k g (n + 1)
    | k + 1, .guard _ e, n => spine k e n
    | _ + 1, l@(.lam ..), n => some (l, n)
    | _ + 1, _, _ => none
  let rec peel : Nat → Tm → Tm
    | k + 1, .lam _ _ b => peel k b
    | _, b => b
  match t with
  | .app (.app f _) _ =>
    let viaGuards := match f with | .guard .. | .app (.guard ..) _ => true | _ => false
    if !viaGuards then none else (spine 16 t 0).map fun (l, n) => peel n l
  | _ => none

/-- Binding strength for parentheses: propositions (1–4), relations (5), sums (6),
products (7), signs (8), atoms (9). -/
def Tm.prec : Tm → Nat
  | .iff .. => 1 | .imp .. => 2 | .or .. => 3 | .and .. => 4
  | .all .. | .ex .. | .the .. => 0
  -- a predicate applied to an argument is read as its body
  | .app (.app (.lam _ _ (.lam _ _ b)) _) _ => b.prec
  | .app (.lam _ _ b) _ => b.prec
  | .eq .. | .lt .. | .le .. => 5
  | .add .. | .sub .. => 6
  | .mul .. | .div .. => 7
  | .neg .. => 8
  -- (what is said where it has a meaning is written as itself: a statement or a sum with its own strength)
  | .guard _ e => if e.prec ≤ 6 then e.prec else 9
  | t => match t.bodyAtArgs with
    | some b => match b with
      | .iff .. => 1 | .imp .. => 2 | .or .. => 3 | .and .. => 4 | .all .. | .ex .. | .the .. => 0
      | .eq .. | .lt .. | .le .. => 5 | .add .. | .sub .. => 6 | .mul .. | .div .. => 7 | .neg .. => 8 | _ => 9
    | none => 9

/-- A numeral or a quotient of numerals (displayed without its coercion to an interval
type, `[0,1]`). -/
def Tm.isNumeral : Tm → Bool
  | .num _ => true
  | .div x y => x.isNumeral && y.isNumeral
  | _ => false

/-- The domain of a limit at infinity, when it is the natural numbers (the limit of a
sequence): the reading says so, since `\lim_{n\to\infty}` and `\lim_{x\to\infty}` are
different limits. -/
def seqDom (D : Tm) (v : String) : String :=
  match D with
  | .lam _ _ (.and (.app (.prim .isNat) (.loc 0)) _) => ",\\ " ++ v ++ "\\in \\mathbb{N}"
  | _ => ""

/-- The end of the name of a family in a reading: a symbol with a place for its subscript
(`M_{\cdot}`, shown as `M_{r}` where it is applied), which tells it from the constant of
the same letter (`M`). -/
def familyMark : String := "_{\\cdot}"

/-- The mark of a family with `k` subscripts (`C_{\cdot,\cdot}`). -/
def familyMarkN (k : Nat) : String := "_{" ++ ",".intercalate (List.replicate k "\\cdot") ++ "}"

/-- The letter and the number of subscripts of the name of a family in a reading. -/
def familyOf (n : String) : Option (String × Nat) :=
  [1, 2, 3, 4].findSome? fun k =>
    if n.endsWith (familyMarkN k) then some ((n.dropEnd (familyMarkN k).length).toString, k) else none

/-- The name of a type that the article binds, from the name of its variable: a capital. -/
def typeName (v : String) : String := if v.length == 1 then v.toUpper else v

/-- The term with its constants at types as constants (their types are not shown in a
reading). -/
def Tm.eraseAt (t : Tm) : Tm :=
  let rec go : Tm → Tm
    -- (a constant at types, said of an object: the object shows the type; a relation of types
    -- keeps them, `\operatorname{Isomorphic}(G,H)`)
    | .app (.constAt i _) x => .app (.const i) (go x)
    | .constAt i (t1 :: t2 :: more) => .constAt i (t1 :: t2 :: more)
    -- (a constant of one type that is said of no object, the characteristic of a ring: the
    -- type is all that says of which, `\operatorname{char}(K)`)
    | .constAt i [t] => .constAt i [t]
    | .constAt i _ => .const i
    -- (a definition at other types, said of an object: the object shows the type; a notion
    -- of types keeps its type, `\operatorname{reduced}(R)`)
    | .app (.globAt i _) x => .app (.glob i) (go x)
    | .app g x => .app (go g) (go x)
    | .lam t d b => .lam t (go d) (go b)
    | .add x y => .add (go x) (go y)
    | .sub x y => .sub (go x) (go y)
    | .mul x y => .mul (go x) (go y)
    | .div x y => .div (go x) (go y)
    | .neg x => .neg (go x)
    | .abs x => .abs (go x)
    | .powNat x n => .powNat (go x) n
    | .cases p v r => .cases (go p) (go v) (go r)
    | .eq x y => .eq (go x) (go y)
    | .lt x y => .lt (go x) (go y)
    | .le x y => .le (go x) (go y)
    | .not p => .not (go p)
    | .and p q => .and (go p) (go q)
    | .or p q => .or (go p) (go q)
    | .imp p q => .imp (go p) (go q)
    | .iff p q => .iff (go p) (go q)
    | .all t b => .all t (go b)
    | .ex t b => .ex t (go b)
    | .guard p e => .guard (go p) (go e)
    | .the t b => .the t (go b)
    | t => t
  go t

/-- `t` without its last `k` arguments, when they are the variables bound last, in order
(`y(s,t)` under `∀s, ∀t`: `y`), through definedness guards. -/
partial def Tm.dropBoundArgs (k : Nat) (t : Tm) (i : Nat := 0) : Option Tm :=
  if i == k then some t else match t with
  | .guard _ e => e.dropBoundArgs k i
  | .app g (.loc j) => if j == i then g.dropBoundArgs k (i + 1) else none
  | _ => none

/-- The names of constants that stand for an operation or place their arguments (`+`,
`#^{-1}`, `\int_0^1`): such a constant is not written alone, as a function. -/
def placedName (n : String) : Bool :=
  n.isEmpty || n.contains '#' || ["+", "-", "\\cdot", "/", "^"].contains n ||
    n.startsWith "\\int" || n.startsWith "\\sum" || n.startsWith "\\prod"

/-- Whether a function can be written alone, by its name (`y`, `\operatorname{copula}(x)`):
a variable, a definition or a constant, or one applied to arguments, with the names of the
definitions and constants that are written around their arguments left out. -/
def Tm.namedFn (cs gs : List String) (t : Tm) : Bool :=
  let rec spine : Tm → Nat → Tm × Nat
    | .app g _, n => spine g (n + 1)
    | .guard _ e, n => spine e n
    | h, n => (h, n)
  match spine t 0 with
  | (.loc _, _) | (.globAt .., _) | (.constAt .., _) => true
  | (.glob i, n) => let nm := gs.getD i ""
    n > 0 || !(nm.startsWith "^" || nm == "\\widehat" || nm.endsWith familyMark || (familyOf nm).isSome)
  | (.const i, n) => let nm := cs.getD i ""
    if n == 0 then !placedName nm
    else !(nm.isEmpty || ["#1", "#2", "#3"].any (fun s => (nm.splitOn s).length > 1) ||
      ["+", "-", "\\cdot", "/", "^"].contains nm || nm.startsWith "\\int" || nm.startsWith "\\sum" ||
      nm.startsWith "\\prod")
  | _ => false

/-- Pointwise equality of two functions, `∀s, ∀t, y(s,t)=f(x)(s)(t)`, read as the equality of
the functions, `y=f(x)`: the number of binders and the two functions (under the binders,
which neither mentions). Only where each side is the function applied to the bound variables,
in order, and nothing else mentions them. -/
partial def Tm.pointwiseEq (cs gs : List String) (t : Tm) (k : Nat := 0) : Option (Nat × Tm × Tm) :=
  match t with
  | .all (.kind _) _ => none
  | .all _ b => b.pointwiseEq cs gs (k + 1)
  | .eq l r =>
    if k == 0 then none else
    match l.dropBoundArgs k, r.dropBoundArgs k with
    | some f, some g =>
      if (List.range k).any (fun j => Compile.occursLoc j f || Compile.occursLoc j g) then none
      else if f.namedFn cs gs && g.namedFn cs gs then some (k, f, g) else none
    | _, _ => none
  | _ => none

/-- The binding strength of a term in a reading: an equality of functions (`Tm.pointwiseEq`)
is an equation. -/
def Tm.texPrec (cs gs : List String) (t : Tm) : Nat :=
  match t with
  -- (a predicate applied to an argument is read as its body)
  | .app (.app (.lam _ _ (.lam _ _ b)) _) _ => b.texPrec cs gs
  | .app (.lam _ _ b) _ => b.texPrec cs gs
  | .guard _ e => let p := e.texPrec cs gs; if p ≤ 6 then p else 9
  | _ => if (t.pointwiseEq cs gs).isSome then 5 else t.prec

/-- The symbol of a class that a hypothesis `P(x)` says the bound variable `x` is in
(`\mathcal{C}(x)`: `\mathcal{C}`; `x\in \mathbb{Z}`: `\mathbb{Z}`): a definition or a constant
named by a symbol, not by a word (`\operatorname{…}`, `\text{…}`). -/
def classSymbol (cs gs : List String) : Tm → Option String
  | .app (.prim .isInt) (.loc 0) => some "\\mathbb{Z}"
  | .app (.prim .isNat) (.loc 0) => some "\\mathbb{N}"
  | .app (.glob i) (.loc 0) => let n := gs.getD i ""; if symbolic n then some n else none
  | .app (.const i) (.loc 0) => let n := cs.getD i ""; if symbolic n && !placedName n then some n else none
  | .guard _ e => classSymbol cs gs e
  | _ => none
where
  symbolic (n : String) : Bool :=
    !(n.isEmpty || n.startsWith "\\operatorname" || n.startsWith "\\text" || n.startsWith "\\mathrm" ||
      n.startsWith "^" || n == "\\widehat" || n.endsWith familyMark || (familyOf n).isSome ||
      n.contains '#')

/-- A predicate applied to its arguments, `(x\mapsto P(x))(a)`, as its body at them, `P(a)`. -/
partial def Tm.betaHead : Tm → Tm
  | .app (.lam _ _ b) a => Tm.subst a 0 b
  | .app f@(.app (.lam ..) _) a => match f.betaHead with
    | .lam _ _ b => Tm.subst a 0 b
    | g => .app g a
  | t => t

/-- Whether a hypothesis of the variable bound last says which object it is: `x=e`, or as an
equality of functions `y=\operatorname{coupling}(x)` (`Tm.pointwiseEq`), with `e` free of it. -/
def Tm.fixesVar (cs gs : List String) (p : Tm) : Bool :=
  match p.betaHead with
  | .eq (.loc 0) e | .eq e (.loc 0) => !Compile.occursLoc 0 e
  | q => match q.pointwiseEq cs gs with
    | some (k, .loc i, g) | some (k, g, .loc i) => i == k && !Compile.occursLoc k g
    | _ => false

/-- The head of a universal binder over `t` whose body is `b` (`\forall x\in T,\ `), and what
remains of the body. A hypothesis of the bound variable is written in the head:
`\forall x\in \mathcal{C},\ ` for `∀x∈T, \mathcal{C}(x) ⇒ B` (a class with a symbol), else
`\forall x\in \mathbb{R}\text{ with }0<x,\ `, and a class before more hypotheses is the domain
(`\forall x\in \mathbb{Z}\text{ with }0<x,\ `). A type of functions (`[0,1]\to [0,1]\to \mathbb{R}`)
is left out where the hypothesis says which function the variable is (`Tm.fixesVar`):
`\forall y\text{ with }y=\operatorname{copula}(x),\ `. -/
def binderHead (cs gs : List String) (ls : List String) (render : List String → Tm → String)
    (t : Ty) (b : Tm) : String × Tm :=
  let v := varNames.getD ls.length "v"
  let plain := "\\forall " ++ v ++ "\\in " ++ t.tex ++ ",\\ "
  match b with
  | .imp p q =>
    if !Compile.occursLoc 0 p then (plain, b) else
    -- (a predicate applied to the variable is read as its body at it)
    let p := p.betaHead
    match classSymbol cs gs p with
    | some c => ("\\forall " ++ v ++ "\\in " ++ c ++ ",\\ ", q)
    | none =>
    -- (a class and more: `\forall x\in \mathbb{Z}\text{ with }0<x,\ `)
    match p.conjuncts with
    | c :: r :: rs =>
      match classSymbol cs gs c with
      | some s =>
        let rest := (r :: rs).dropLast.foldr Tm.and ((r :: rs).getLast?.getD r)
        let h := render (v :: ls) rest
        let h := if rest.texPrec cs gs < 3 then "(" ++ h ++ ")" else h
        ("\\forall " ++ v ++ "\\in " ++ s ++ "\\text{ with }" ++ h ++ ",\\ ", q)
      | none => withHyp v p q
    | _ => withHyp v p q
  | _ => (plain, b)
where
  withHyp (v : String) (p q : Tm) : String × Tm :=
      let dom := match t with | .fn .. => if p.fixesVar cs gs then "" else "\\in " ++ t.tex | _ => "\\in " ++ t.tex
      let h := render (v :: ls) p
      let h := if p.texPrec cs gs < 3 then "(" ++ h ++ ")" else h
      ("\\forall " ++ v ++ dom ++ "\\text{ with }" ++ h ++ ",\\ ", q)

/-- The variables of nested functions on the whole of their types, `z\mapsto (s\mapsto zs)`,
written as one function of several variables, `(z,s)\mapsto zs`: the names, the body and the
names of the locals of the body. -/
def Tm.lamVars : Tm → List String → List String → List String × Tm × List String
  | .lam _ .tt b, vs, ls => let v := varNames.getD ls.length "v"; b.lamVars (vs ++ [v]) (v :: ls)
  | b, vs, ls => (vs, b, ls)

partial def Tm.texCore (cs gs : List String) (ls : List String) : Tm → String
  | .glob i => gs.getD i s!"g_{i}"
  | .globAt i σ => gs.getD i s!"g_{i}" ++ "(" ++ ", ".intercalate (σ.map fun e => e.2.tex) ++ ")"
  | .loc i => ls.getD i s!"v_{i}"
  | .prim p => p.tex
  | .const i => cs.getD i s!"c_{i}"
  | .app (.app (.app (.prim .finSum) a) b) (.lam _ _ body) =>
    let v := varNames.getD ls.length "k"
    "\\sum_{" ++ v ++ "=" ++ a.texCore cs gs ls ++ "}^{" ++ b.texCore cs gs ls ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  | .app (.app (.app (.prim .finProd) a) b) (.lam _ _ body) =>
    let v := varNames.getD ls.length "k"
    "\\prod_{" ++ v ++ "=" ++ a.texCore cs gs ls ++ "}^{" ++ b.texCore cs gs ls ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  -- a sum (product) over the elements of a finite set; a set that is written out, as `\{u : φ\}`
  | .app (.app (.prim .sumOn) s) (.lam _ _ body) =>
    let v := varNames.getD ls.length "k"
    let set := match s with
      | .lam _ _ b => let u := varNames.getD (ls.length + 1) "u"; "\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: ls) ++ "\\}"
      | _ => s.texCore cs gs ls
    "\\sum_{" ++ v ++ "\\in " ++ set ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  | .app (.app (.prim .prodOn) s) (.lam _ _ body) =>
    let v := varNames.getD ls.length "k"
    let set := match s with
      | .lam _ _ b => let u := varNames.getD (ls.length + 1) "u"; "\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: ls) ++ "\\}"
      | _ => s.texCore cs gs ls
    "\\prod_{" ++ v ++ "\\in " ++ set ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  | .app (.app (.prim .series) a) (.lam _ _ body) =>
    let v := varNames.getD ls.length "k"
    "\\sum_{" ++ v ++ "=" ++ a.texCore cs gs ls ++ "}^{\\infty}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  | .app (.app (.prim .seriesConv) a) (.lam _ _ body) =>
    let v := varNames.getD ls.length "k"
    "\\sum_{" ++ v ++ "=" ++ a.texCore cs gs ls ++ "}^{\\infty}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s) ++ "\\text{ converges}"
  | .app (.app (.app (.prim .limAt) a) _) (.lam _ _ body) =>
    let v := varNames.getD ls.length "x"
    "\\lim_{" ++ v ++ "\\to " ++ a.texCore cs gs ls ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  | .app (.app (.app (.prim .limAtConv) a) _) (.lam _ _ body) =>
    let v := varNames.getD ls.length "x"
    "\\lim_{" ++ v ++ "\\to " ++ a.texCore cs gs ls ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s) ++ "\\text{ exists}"
  | .app (.app (.prim .limTop) D) (.lam _ _ body) =>
    let v := varNames.getD ls.length "x"
    "\\lim_{" ++ v ++ "\\to\\infty" ++ seqDom D v ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s)
  | .app (.app (.prim .limTopConv) D) (.lam _ _ body) =>
    let v := varNames.getD ls.length "x"
    "\\lim_{" ++ v ++ "\\to\\infty" ++ seqDom D v ++ "}" ++ (let s := body.texCore cs gs (v :: ls); if body.prec < 7 then "(" ++ s ++ ")" else s) ++ "\\text{ exists}"
  -- for almost every real number
  | .app (.prim .ae) (.lam t _ b) => let v := varNames.getD ls.length "v"
    "\\text{for almost every }" ++ v ++ "\\in " ++ t.tex ++ ",\\ " ++ b.texCore cs gs (v :: ls)
  | .app (.prim .factorial) x => (match unguard x with | .app (.prim .factorial) _ => "(" ++ x.texCore cs gs ls ++ ")" | _ => base x) ++ "!"
  | .app (.app (.prim .binom) x) y => "\\binom{" ++ x.texCore cs gs ls ++ "}{" ++ y.texCore cs gs ls ++ "}"
  | .app (.guard _ (.app (.prim .binom) x)) y => "\\binom{" ++ x.texCore cs gs ls ++ "}{" ++ y.texCore cs gs ls ++ "}"
  | .app (.app (.prim .zpow) x) y => "{" ++ base x ++ "}^{" ++ y.texCore cs gs ls ++ "}"
  | .app (.prim .isInt) x => x.texCore cs gs ls ++ "\\in \\mathbb{Z}"
  | .app (.prim .isNat) x => x.texCore cs gs ls ++ "\\in \\mathbb{N}"
  | .app (.prim .floor) x => "\\lfloor " ++ x.texCore cs gs ls ++ "\\rfloor"
  | .app (.prim .ceil) x => "\\lceil " ++ x.texCore cs gs ls ++ "\\rceil"
  | .app (.app (.prim .rpow) x) y => "{" ++ base x ++ "}^{" ++ y.texCore cs gs ls ++ "}"
  | .app (.app (.prim .min) x) y => "\\min\\{" ++ x.texCore cs gs ls ++ "," ++ y.texCore cs gs ls ++ "\\}"
  | .app (.app (.prim .max) x) y => "\\max\\{" ++ x.texCore cs gs ls ++ "," ++ y.texCore cs gs ls ++ "\\}"
  | .app (.app (.app (.app (.prim .hasDerivWithin) f) s) x) d =>
      "(" ++ f.texCore cs gs ls ++ ")'(" ++ x.texCore cs gs ls ++ ")=" ++ d.texCore cs gs ls ++ "\\text{ within }" ++ s.texCore cs gs ls
  -- a property of a function on a domain: `continuous(f) on {x : …}`
  | .app (.app (.prim .continuousOn) f) (.lam _ _ body) =>
      let v := varNames.getD ls.length "t"
      Prim.continuousOn.tex ++ "(" ++ f.texCore cs gs ls ++ ")\\text{ on }\\{" ++ v ++ ":" ++ body.texCore cs gs (v :: ls) ++ "\\}"
  | .app (.app (.prim .concaveOn) f) (.lam _ _ body) =>
      let v := varNames.getD ls.length "t"
      Prim.concaveOn.tex ++ "(" ++ f.texCore cs gs ls ++ ")\\text{ on }\\{" ++ v ++ ":" ++ body.texCore cs gs (v :: ls) ++ "\\}"
  | .app (.app (.prim .strictMonoOn) f) (.lam _ _ body) =>
      let v := varNames.getD ls.length "t"
      Prim.strictMonoOn.tex ++ "(" ++ f.texCore cs gs ls ++ ")\\text{ on }\\{" ++ v ++ ":" ++ body.texCore cs gs (v :: ls) ++ "\\}"
  | .app (.app (.prim (.fnProp k)) f) (.lam _ _ body) =>
      let v := varNames.getD ls.length "t"
      Prim.tex (.fnProp k) ++ "(" ++ f.texCore cs gs ls ++ ")\\text{ on }\\{" ++ v ++ ":" ++ body.texCore cs gs (v :: ls) ++ "\\}"
  -- an integral over a ray or the line: over the set of its variable
  | .app (.app (.prim .integralOn) (.lam _ _ cond)) (.lam _ _ body) =>
      let v := varNames.getD ls.length "t"
      let ends : Option (String × String) := match cond with
        | .tt => some ("-\\infty", "\\infty")
        | .le (.loc 0) c => some ("-\\infty", c.texCore cs gs (v :: ls))
        | .le a (.loc 0) => some (a.texCore cs gs (v :: ls), "\\infty")
        | _ => none
      (match ends with
        | some (a, b) => "\\int_{" ++ a ++ "}^{" ++ b ++ "}"
        | none => "\\int_{\\{" ++ v ++ ":" ++ cond.texCore cs gs (v :: ls) ++ "\\}}") ++
        body.texCore cs gs (v :: ls) ++ "\\,d" ++ v
  | .app (.app (.app (.prim .intervalIntegral) a) b) (.lam _ _ body) =>
      let v := varNames.getD ls.length "t"
      "\\int_{" ++ a.texCore cs gs ls ++ "}^{" ++ b.texCore cs gs ls ++ "}" ++ body.texCore cs gs (v :: ls) ++ "\\,d" ++ v
  -- a constant of the vocabulary named by an operator (a method of a type: `+` on the
  -- complex numbers) is written as that operator: `+`, `-`, `\cdot`, `/` between its
  -- arguments, `^` as a power, `\sum` and `\prod` as sums; `#` in its name stands for
  -- its argument (`\lvert#\rvert`), and an empty name is its argument (a real number
  -- as an element of the type)
  | .app (.app (.app (.const i) a) b) (.lam ty d body) =>
    let n := cs.getD i s!"c_{i}"
    if n == "\\sum" || n == "\\prod" then
      let v := varNames.getD ls.length "k"
      n ++ "_{" ++ v ++ "=" ++ a.texCore cs gs ls ++ "}^{" ++ b.texCore cs gs ls ++ "}" ++ cwrap 7 body (v :: ls)
    else (Tm.app (.app (.const i) a) b).texCore cs gs ls ++ "(" ++ (Tm.lam ty d body).texCore cs gs ls ++ ")"
  | .app (.app (.const i) x) y =>
    let n := cs.getD i s!"c_{i}"
    match n with
    | "+" => cwrap 6 x ls ++ "+" ++ cwrap 7 y ls
    | "-" => cwrap 6 x ls ++ "-" ++ cwrap 7 y ls
    | "\\cdot" => (if openEnd x then "(" ++ x.texCore cs gs ls ++ ")" else cwrap 7 x ls) ++ "\\," ++ cwrap 8 y ls
    | "/" => "\\frac{" ++ x.texCore cs gs ls ++ "}{" ++ y.texCore cs gs ls ++ "}"
    | "^" =>
      -- (a base that is an operation of the vocabulary, `(gh)^{-1}`, in parentheses)
      let t := x.texCore cs gs ls
      -- (also a local that stands for such an operation, the argument of a vocabulary's function)
      let opText := t.contains '+' || t.contains '-' || (t.splitOn "\\,").length > 1 || (t.splitOn "\\frac").length > 1
      let infixBase := match x with
        | .app (.app (.const j) _) _ => ["+", "-", "\\cdot", "/"].contains (cs.getD j "")
        | .loc _ => opText
        | _ => false
      -- (and a base with a superscript of its own, `(g^{-1})^{2}`)
      let supBase := match x with
        | .app (.const j) _ => (cs.getD j "").startsWith "#^"
        | _ => false
      if infixBase || supBase then "(" ++ t ++ ")^{" ++ y.texCore cs gs ls ++ "}"
      else "{" ++ (if cprec x < 9 then "(" ++ t ++ ")" else base x) ++ "}^{" ++ y.texCore cs gs ls ++ "}"
    | _ =>
      -- an integral of the vocabulary against a distribution function
      -- (`\int_{[0,1]^2}`), of a function of two points: over its variables
      let against : Option String := match y with
        | .lam _ _ (.lam _ _ body) =>
          if n.startsWith "\\int" then
            let u := varNames.getD ls.length "u"
            let v := varNames.getD (ls.length + 1) "v"
            let s := body.texCore cs gs (v :: u :: ls)
            some (n ++ " " ++ (if body.prec < 7 then "(" ++ s ++ ")" else s) ++ "\\,\\mathrm{d}" ++
              cwrap 9 x ls ++ "(" ++ u ++ "," ++ v ++ ")")
          else none
        | _ => none
      if let some s := against then s else
      -- a sum or a product of the vocabulary over the elements of a set (`\sum_{#1}#2`), of a
      -- function: over its variable, `\sum_{v\in A}f(v)`
      let over : Option String := match y with
        | .lam _ _ body =>
          if n == "\\sum_{#1}#2" || n == "\\prod_{#1}#2" then
            let v := varNames.getD ls.length "k"
            -- (over all elements of a type: the type)
            let set := match x with
              | .lam t _ .tt => t.tex
              | _ => x.texCore cs gs ls
            let b := body.texCore cs gs (v :: ls)
            some ((n.replace "#1" (v ++ "\\in " ++ set)).replace "#2"
              (if body.prec < 7 then "(" ++ b ++ ")" else b))
          else none
        | _ => none
      if let some s := over then s else
      -- `#1` and `#2` in the name stand for the two arguments
      if (n.splitOn "#1").length > 1 then
        -- (an operation written between its arguments, the join and the meet of a lattice: an
        -- argument that is such an operation is in parentheses, `(a\vee b)\wedge c`; a tensor
        -- product of tensor products, `(X\otimes Y)\otimes Z`)
        let between : List String := ["#1\\vee #2", "#1\\wedge #2", "#1\\otimes #2"]
        let arg (a : Tm) : String :=
          let t := a.texCore cs gs ls
          match a with
          | .app (.app (.const j) _) _ => if between.contains n && between.contains (cs.getD j "") then "(" ++ t ++ ")" else t
          | _ => t
        fill (fill n "#1" x (arg x)) "#2" y (arg y)
      else (Tm.app (.const i) x).texCore cs gs ls ++ "(" ++ arg y ++ ")"
  | .app (.const i) x =>
    let n := cs.getD i s!"c_{i}"
    -- an integral of the vocabulary (`\int_0^1`), of a function: over its variable
    let integral : Option String := match x with
      | .lam _ _ body =>
        if n.startsWith "\\int" then
          let v := varNames.getD ls.length "v"
          let s := body.texCore cs gs (v :: ls)
          some (n ++ " " ++ (if body.prec < 7 then "(" ++ s ++ ")" else s) ++ "\\,d" ++ v)
        else none
      | _ => none
    if let some s := integral then s
    else if n.isEmpty then x.texCore cs gs ls
    -- (a numeral as an element of a type is written alone)
    else if n.startsWith "\\langle #\\rangle" && x.isNumeral then x.texCore cs gs ls
    else if n == "-" then
      let twice := match unguard x with
        | .app (.const j) _ => cs.getD j "" == "-"
        | _ => false
      "-" ++ (if twice then "(" ++ x.texCore cs gs ls ++ ")" else cwrap 8 x ls)
    -- (a superscript after the argument, `#^{-1}`: an argument with a superscript or an operation
    -- of its own in parentheses, `(A^{\top})^{-1}`)
    else if n.startsWith "#^" || n.startsWith "#_" then
      let t := x.texCore cs gs ls
      let t := if cprec x < 9 || t.contains '^' then "(" ++ t ++ ")" else t
      "".intercalate (n.splitOn "#" |>.intersperse t)
    else if (n.splitOn "#").length > 1 then fill n "#" x (x.texCore cs gs ls)
    else n ++ "(" ++ arg x ++ ")"
  -- a domain predicate applied to an argument: read it about the argument
  -- (the argument stands where the variable does: one that is no atom, in parentheses, so
  -- that `x\,x` of `1-e` is not printed `1-e\,1-e`)
  | .app (.app (.lam _ _ (.lam _ _ b)) x) y => b.texCore cs gs (y.texCore cs gs ls :: x.texCore cs gs ls :: ls)
  | .app (.lam _ _ b) x =>
    -- (a sum or a difference stands where the variable does: in parentheses where the body
    -- has the variable in a product or behind a minus sign, so that `x\,x` of `1-e` is not printed `1-e\,1-e`;
    -- a term that is no atom in parentheses where the variable is the base of a power or has a factorial)
    let probe := b.texCore cs gs ("\u0001" :: ls)
    let has (s : String) : Bool := (probe.splitOn s).length > 1
    let t := x.texCore cs gs ls
    let t := if has "{\u0001}^" || has "\u0001!" then (if cprec x < 9 then "(" ++ t ++ ")" else base x)
      else if has "\u0001\\," && openEnd x then "(" ++ t ++ ")"
      else if has "\u0001\\," || has "\\,\u0001" || has "-\u0001" then cwrap 7 x ls else t
    b.texCore cs gs (t :: ls)
  -- a family applied index by index, the first inside its domain: `B_{r,a}`
  | .app (.guard _ (.app f x)) y => (Tm.app (.app f x) y).texCore cs gs ls
  -- a function of several variables: `f(x,y)` (definedness guards are not shown)
  -- a partial derivative of multi-index order at a point: `\partial^{(i,j)}f(x,y)`
  | .app (.app f x) y =>
    -- a function of the vocabulary applied argument by argument through the guards of its
    -- domains (`the multinomial coefficient of $4$ over $1$, $2$ and $1$`): its body at the
    -- arguments
    let rec lamSpine : Nat → Tm → List Tm → Option (Tm × List Tm)
      | 0, _, _ => none
      | k + 1, .app g a, acc => lamSpine k g (a :: acc)
      | k + 1, .guard _ e, acc => lamSpine k e acc
      | _ + 1, t@(.lam ..), acc => some (t, acc)
      | _ + 1, _, _ => none
    let rec atArgs : Nat → Tm → List Tm → List String → String
      | k + 1, .lam _ _ b, a :: rest, ls' =>
        let t := a.texCore cs gs ls
        atArgs k b rest ((if a.prec < 9 then "(" ++ t ++ ")" else t) :: ls')
      | _, b, rest, ls' => b.texCore cs gs ls' ++ String.join (rest.map fun a => "(" ++ a.texCore cs gs ls ++ ")")
    let viaGuards := match f with | .guard .. | .app (.guard ..) _ => true | _ => false
    match (if viaGuards then lamSpine 16 f [x, y] else none) with
    | some (lm, args) => atArgs (args.length + 1) lm args ls
    | none =>
    -- a constant of three arguments whose name places them (`#1_{#2,#3}`)
    let three : Option String := match f with
      | .app (.const i) w =>
        let n := cs.getD i s!"c_{i}"
        if (n.splitOn "#3").length > 1 then
          some (((n.replace "#1" (w.texCore cs gs ls)).replace "#2" (x.texCore cs gs ls)).replace "#3" (y.texCore cs gs ls))
        else none
      | _ => none
    if let some s := three then s else
    let rec mspine : Nat → Tm → List Tm → Option (Nat × Tm × List Tm)
      | 0, _, _ => none
      | k + 1, .app g a, acc => mspine k g (a :: acc)
      | k + 1, .guard _ e, acc => mspine k e acc
      | _ + 1, .the _ (.app (.app (.prim (.partialMulti n)) F) (.loc 0)), acc => some (n, F, acc)
      | _ + 1, _, _ => none
    let multi : Option String := match mspine 32 f [x, y] with
      | some (n, F, args) =>
        if n < args.length then
          let v := varNames.getD ls.length "v"
          some ("\\partial^{(" ++ ",".intercalate ((args.take n).map (·.texCore cs gs ls)) ++ ")}" ++
            F.texCore cs gs (v :: ls) ++ "(" ++ ",".intercalate ((args.drop n).map (·.texCore cs gs ls)) ++ ")")
        else none
      | none => none
    match multi with
    | some s => s
    | none =>
    let rec spine : Nat → Tm → List Tm → Option (Nat × List Tm)
      | 0, _, _ => none
      | k + 1, .app g a, acc => spine k g (a :: acc)
      | k + 1, .guard _ e, acc => spine k e acc
      | _ + 1, .glob i, acc => some (i, acc)
      | _ + 1, .loc i, acc => some (1000000 + i, acc)
      | _ + 1, _, _ => none
    match spine 16 f [x, y] with
    | some (i, args) =>
      let n := if i ≥ 1000000 then ls.getD (i - 1000000) "?" else gs.getD i s!"g_{i}"
      if n.startsWith "^" || n == "\\widehat" then
        (Tm.app f x).texCore cs gs ls ++ "(" ++ arg y ++ ")"
      -- a family at its index: `S_{s}(u,v)`
      else if let some (base, k) := familyOf n then
        if args.length < k then n ++ "(" ++ ",".intercalate (args.map (·.texCore cs gs ls)) ++ ")" else
        let rest := args.drop k
        base ++ "_{" ++ ",".intercalate ((args.take k).map (·.texCore cs gs ls)) ++ "}" ++
          (if rest.isEmpty then "" else "(" ++ ",".intercalate (rest.map (·.texCore cs gs ls)) ++ ")")
      else n ++ "(" ++ ",".intercalate (args.map (·.texCore cs gs ls)) ++ ")"
    | none => (Tm.app f x).texCore cs gs ls ++ "(" ++ arg y ++ ")"
  | .app (.glob i) x =>
    let n := gs.getD i s!"g_{i}"
    if n.startsWith "^" then "{" ++ base x ++ "}" ++ n
    else if n == "\\widehat" then "\\widehat{" ++ x.texCore cs gs ls ++ "}"
    else if n.endsWith familyMark then (n.dropEnd familyMark.length).toString ++ "_{" ++ x.texCore cs gs ls ++ "}"
    else if (familyOf n).isSome then n ++ "(" ++ x.texCore cs gs ls ++ ")"
    else n ++ "(" ++ arg x ++ ")"
  | .app f x => (match f with
      | .lam .. => "(" ++ f.texCore cs gs ls ++ ")"
      | _ => f.texCore cs gs ls) ++ "(" ++ arg x ++ ")"
  -- a function on the whole of its type, of one or several variables: `(z,s)\mapsto zs`
  -- (`Tm.lamVars`)
  | .lam _ .tt b =>
    let v := varNames.getD ls.length "v"
    let (vs, body, ls') := b.lamVars [v] (v :: ls)
    "(" ++ (if vs.length == 1 then v else "(" ++ ",".intercalate vs ++ ")") ++ "\\mapsto " ++
      body.texCore cs gs ls' ++ ")"
  -- (on a part of its type: the type and the condition)
  | .lam t d b =>
    let v := varNames.getD ls.length "v"
    "(" ++ v ++ "\\in " ++ t.tex ++ "\\,[" ++ d.texCore cs gs (v :: ls) ++ "]" ++ "\\mapsto " ++ b.texCore cs gs (v :: ls) ++ ")"
  | .num n => toString n
  | .add x y => wrap 6 x ++ "+" ++ wrapR 7 y
  | .sub x y => wrap 6 x ++ "-" ++ wrapR 7 y
  | .mul x y => (if openEnd x then "(" ++ x.texCore cs gs ls ++ ")" else wrap 7 x) ++ "\\," ++ wrapR 8 y
  | .div x y => "\\frac{" ++ x.texCore cs gs ls ++ "}{" ++ y.texCore cs gs ls ++ "}"
  | .neg x => "-" ++ (match unguard x with | .neg _ => "(" ++ x.texCore cs gs ls ++ ")" | _ => wrap 8 x)
  | .abs x => "\\lvert " ++ x.texCore cs gs ls ++ "\\rvert"
  | .powNat x n =>
    -- (a base that is an operation or has a superscript of its own, of a vocabulary's type:
    -- `(a+b)^{2}`, `(g^{-1})^{2}`)
    let own := match x with
      | .app (.const j) _ => (cs.getD j "").startsWith "#^"
      | _ => cprec x < 9 && x.prec == 9
    if own then "(" ++ x.texCore cs gs ls ++ ")^{" ++ toString n ++ "}"
    else "{" ++ base x ++ "}^{" ++ toString n ++ "}"
  | .cases c v r => "\\begin{cases}" ++ v.texCore cs gs ls ++ "&" ++ c.texCore cs gs ls ++ "\\\\" ++
      (cases r) ++ "\\end{cases}"
  | .undef _ => "\\bot"
  | .eq x y => wrap 1 x ++ "=" ++ wrap 1 y
  | .lt x y => wrap 1 x ++ "<" ++ wrap 1 y
  | .le x y => wrap 1 x ++ "\\le " ++ wrap 1 y
  | .tt => "\\top"
  -- a finite set: it has a number of elements (the condition of a sum over its elements)
  | .ex .real (.app (.app (.prim .cardIs) s) (.loc 0)) =>
    (match s with
      | .lam _ _ b => let u := varNames.getD (ls.length + 1) "u"; "\\#\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: "" :: ls) ++ "\\}"
      | _ => "\\#" ++ (let x := s.texCore cs gs ("" :: ls); if s.prec < 9 then "(" ++ x ++ ")" else x)) ++ "<\\infty"
  -- an infinite set: it has no number of elements
  | .not (.ex .real (.app (.app (.prim .cardIs) (.lam _ _ b)) (.loc 0))) =>
    let v := varNames.getD (ls.length + 1) "u"
    "\\#\\{" ++ v ++ " : " ++ b.texCore cs gs (v :: "" :: ls) ++ "\\}=\\infty"
  | .not .tt => "\\bot"
  | .not p => "\\neg " ++ wrap 9 p
  | .and p q => wrap 5 p ++ "\\land " ++ wrap 4 q
  | .or p q => wrap 4 p ++ "\\lor " ++ wrap 3 q
  | .imp p q => wrap 3 p ++ "\\Rightarrow " ++ wrap 2 q
  | .iff p q => wrap 2 p ++ "\\Leftrightarrow " ++ wrap 2 q
  -- a type that the article binds: a capital letter, which the types of its elements name
  | .all (.kind n) b => let v := typeName (varNames.getD ls.length "v")
    "\\forall " ++ v ++ "\\in \\mathrm{Type},\\ " ++ (b.texCore cs gs (v :: ls)).replace (Ty.tex (.tvar n)) v
  | .ex (.kind n) b => let v := typeName (varNames.getD ls.length "v")
    "\\exists " ++ v ++ "\\in \\mathrm{Type},\\ " ++ (b.texCore cs gs (v :: ls)).replace (Ty.tex (.tvar n)) v
  -- an equality of functions, `∀s, y(s)=f(s)`: `y=f` (`Tm.pointwiseEq`)
  | .all t b => match (Tm.all t b).pointwiseEq cs gs with
    | some (k, f, g) =>
      let ls' := List.replicate k "?" ++ ls
      f.texCore cs gs ls' ++ "=" ++ g.texCore cs gs ls'
    -- (a hypothesis of the variable in the head: `binderHead`)
    | none =>
      let v := varNames.getD ls.length "v"
      let (h, body) := binderHead cs gs ls (fun ls' u => u.texCore cs gs ls') t b
      h ++ body.texCore cs gs (v :: ls)
  | .ex t b => let v := varNames.getD ls.length "v"
    "\\exists " ++ v ++ "\\in " ++ t.tex ++ ",\\ " ++ b.texCore cs gs (v :: ls)
  | .constAt i tys => cs.getD i s!"c_{i}" ++ (if tys.isEmpty then "" else "(" ++ ",".intercalate (tys.map Ty.tex) ++ ")")
  | .numAt n _ => toString n
  -- a structure of a class on a type: `\operatorname{Group}(G)`
  | .inst c => c.tex
  | .guard _ e => e.texCore cs gs ls
  -- the least upper (greatest lower) bound of a set, as `\sup` and `\inf` compile
  | .the .real (.and (.all .real (.imp p (.le (.loc 0) (.loc 1))))
      (.all .real (.imp (.all .real (.imp _ (.le (.loc 0) (.loc 1)))) (.le (.loc 1) (.loc 0))))) =>
    let v := varNames.getD ls.length "v"
    "\\sup\\{" ++ v ++ "\\in \\mathbb{R} : " ++ p.texCore cs gs (v :: "\\_" :: ls) ++ "\\}"
  | .the .real (.and (.all .real (.imp p (.le (.loc 1) (.loc 0))))
      (.all .real (.imp (.all .real (.imp _ (.le (.loc 1) (.loc 0)))) (.le (.loc 0) (.loc 1))))) =>
    let v := varNames.getD ls.length "v"
    "\\inf\\{" ++ v ++ "\\in \\mathbb{R} : " ++ p.texCore cs gs (v :: "\\_" :: ls) ++ "\\}"
  -- a (partial) derivative: `\frac{d}{ds} f(s,y)|_{s=x}`
  | .the .real (.app (.app (.app (.app (.prim .hasDerivWithin) (.lam _ _ body)) (.lam _ _ .tt)) x) (.loc 0)) =>
    let z := varNames.getD ls.length "z"
    let v := varNames.getD (ls.length + 1) "v"
    "\\tfrac{\\mathrm{d}}{\\mathrm{d}" ++ v ++ "}" ++ body.texCore cs gs (v :: z :: ls) ++
      "\\big|_{" ++ v ++ "=" ++ x.texCore cs gs (z :: ls) ++ "}"
  -- the partial derivatives of every order of `f`
  | .the _ (.app (.app (.prim (.partialMulti _)) f) (.loc 0)) =>
    let v := varNames.getD ls.length "v"
    "\\partial^{\\bullet}" ++ f.texCore cs gs (v :: ls)
  -- a norm or an integral over `ℝⁿ`
  | .the .real (.app (.app (.prim p) f) (.loc 0)) =>
    let v := varNames.getD ls.length "v"
    let fs := f.texCore cs gs (v :: ls)
    match p with
    | .l2NormN _ => "\\lVert " ++ fs ++ "\\rVert_{L^2}"
    | .supNormN _ => "\\lVert " ++ fs ++ "\\rVert_{L^\\infty}"
    | .integralN n => "\\int_{\\mathbb{R}^{" ++ toString n ++ "}} " ++ fs
    -- the number of elements of a set
    | .cardIs => match f with
      | .lam _ _ b =>
        let u := varNames.getD (ls.length + 1) "u"
        "\\#\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: v :: ls) ++ "\\}"
      | _ => "\\#" ++ fs
    | _ => "\\iota " ++ v ++ "\\in \\mathbb{R}.\\ " ++ (Tm.app (.app (.prim p) f) (.loc 0)).texCore cs gs (v :: ls)
  -- a derivative within a domain (one-sided at an end point)
  | .the .real (.app (.app (.app (.app (.prim .hasDerivWithin) (.lam _ _ body)) dom) x) (.loc 0)) =>
    let z := varNames.getD ls.length "z"
    let v := varNames.getD (ls.length + 1) "v"
    "\\tfrac{\\mathrm{d}}{\\mathrm{d}" ++ v ++ "}" ++ body.texCore cs gs (v :: z :: ls) ++
      "\\big|_{" ++ v ++ "=" ++ x.texCore cs gs (z :: ls) ++ "}^{" ++ (Tm.app dom (.loc 0)).texCore cs gs (v :: z :: ls) ++ "}"
  | .the t b => let v := varNames.getD ls.length "v"
    "\\iota " ++ v ++ "\\in " ++ t.tex ++ ".\\ " ++ b.texCore cs gs (v :: ls)
where
  /-- An argument in the parentheses of an application: a function written out without
  parentheses of its own, `\operatorname{Int}(t\mapsto f(t))`. -/
  arg (t : Tm) : String :=
    let s := t.texCore cs gs ls
    match unguard t with
    | .lam .. => if s.startsWith "(" && s.endsWith ")" then ((s.drop 1).dropEnd 1).toString else s
    | _ => s
  /-- The name `n` with its place `hole` filled by the argument `t`, written `s`: a function
  written out has no parentheses of its own where the name puts brackets around it
  (`\mathbb{E}_{y}\bigl[(z,s)\mapsto zs\bigr]`). -/
  fill (n hole : String) (t : Tm) (s : String) : String :=
    let bare := match unguard t with
      | .lam .. => if s.startsWith "(" && s.endsWith ")" then ((s.drop 1).dropEnd 1).toString else s
      | _ => s
    let n := ["(" ++ hole ++ ")", "[" ++ hole ++ "]", "[" ++ hole ++ "\\bigr]", "{" ++ hole ++ "}"].foldl
      (fun n h => n.replace h (h.replace hole bare)) n
    n.replace hole s
  /-- `t` without what is not shown around it: definedness guards, and constants with an
  empty name (an element of a type as a number). -/
  unguard : Tm → Tm
    | .guard _ e => unguard e
    | .app (.const i) e => if (cs.getD i "x").isEmpty then unguard e else .app (.const i) e
    | t => t
  /-- `t`, parenthesized when it binds more loosely than `p`. -/
  wrap (p : Nat) (t : Tm) : String :=
    let s := t.texCore cs gs ls
    if t.texPrec cs gs < p then "(" ++ s ++ ")" else s
  /-- The body of a sum, a product or a limit goes on to the right: it takes in a factor that is written behind it. So
  `(\sum_{k=1}^{n}k)\,n` has parentheses, and `n\,\sum_{k=1}^{n}k` needs none. -/
  openEnd : Tm → Bool
    | .app (.app (.app (.prim .finSum) _) _) (.lam ..) | .app (.app (.app (.prim .finProd) _) _) (.lam ..)
    | .app (.app (.prim .sumOn) _) (.lam ..) | .app (.app (.prim .prodOn) _) (.lam ..) | .app (.app (.prim .series) _) (.lam ..)
    | .app (.app (.app (.prim .limAt) _) _) (.lam ..) | .app (.app (.prim .limTop) _) (.lam ..) => true
    | .app (.app (.app (.const i) _) _) (.lam ..) => ["\\sum", "\\prod"].contains (cs.getD i "")
    | .app (.app (.const i) _) y => match cs.getD i "", y with
      | "\\cdot", _ => openEnd y
      | "\\sum_{#1}#2", .lam .. | "\\prod_{#1}#2", .lam .. => true
      | _, _ => false
    | .app (.lam _ _ b) _ => openEnd b
    | .mul _ y => openEnd y
    | .neg x => openEnd x
    | .guard _ e => openEnd e
    | _ => false
  /-- A power, or an integral, whose `dx` would take the exponent. -/
  powerOrIntegral : Tm → Bool
    | .powNat .. | .app (.app (.prim .rpow) _) _ | .app (.app (.prim .zpow) _) _
    | .app (.app (.prim .integralOn) _) (.lam ..) | .app (.app (.app (.prim .intervalIntegral) _) _) (.lam ..) => true
    | .app (.app (.const i) _) y => let n := cs.getD i ""; n == "^" || (n.startsWith "\\int" && y matches .lam ..)
    | .app (.const i) x => let n := cs.getD i ""; n.startsWith "#^" || (n.startsWith "\\int" && x matches .lam ..)
    | .app (.glob i) _ => (gs.getD i "").startsWith "^"
    | .app (.lam _ _ b) _ => powerOrIntegral b
    | .guard _ e => powerOrIntegral e
    | _ => false
  /-- `t` as the base of a power, and in front of `!`: `(\sum_{k=1}^{n}k)^{2}` is not `\sum_{k=1}^{n}k^{2}`, and `(x^{2})^{3}` is not
  `x^{23}`. -/
  base (t : Tm) : String :=
    if openEnd t || powerOrIntegral t then "(" ++ t.texCore cs gs ls ++ ")" else wrap 9 t
  /-- The right operand of a sum, a difference or a product: a negative term is put in
  parentheses, so that `x\,(-y)` is not printed as `x\,-y`, which reads as a difference. -/
  wrapR (p : Nat) (t : Tm) : String :=
    match t with
    | .neg _ => "(" ++ t.texCore cs gs ls ++ ")"
    | _ => wrap p t
  /-- The binding strength of a term, with the constants named by operators. -/
  cprec (t : Tm) : Nat := match t with
    | .app (.app (.const i) _) _ => match cs.getD i "" with
      | "+" | "-" => 6
      | "\\cdot" => 7
      | _ => t.texPrec cs gs
    | .app (.const i) x =>
      let n := cs.getD i ""
      if n == "-" then 8 else if n.isEmpty then cprec x else t.prec
    | .guard _ e => cprec e
    | _ => t.texPrec cs gs
  /-- `t` in the names `ls`, in parentheses if it binds less than `p`. -/
  cwrap (p : Nat) (t : Tm) (ls : List String) : String :=
    let s := t.texCore cs gs ls
    if cprec t < p then "(" ++ s ++ ")" else s
  cases : Tm → String
    | .cases c v r => v.texCore cs gs ls ++ "&" ++ c.texCore cs gs ls ++ "\\\\" ++ cases r
    | .undef _ => ""
    -- (the value elsewhere)
    | r => r.texCore cs gs ls ++ "&\\text{otherwise}"

/-- The reading of a whole statement: its binders and hypotheses, the chain
`\forall x\in \mathcal{C},\ \forall y\text{ with }…,\ A\Rightarrow `, and its conclusion. A
hypothesis that ends in a binder needs no parentheses there (`A\Rightarrow \forall y,\ B`). A
conclusion that is a conjunction of several equations, and long (60 characters or more), is
written one equation to a line, after the binders and hypotheses on a line of their own
(`\begin{array}{l}`: LaTeX's `aligned` breaks on `\operatorname` with `mathtools`, and KaTeX
renders both). A function at the top (the value of a definition) keeps the types of its
variables: they are the types of the definition's arguments. -/
partial def Tm.texTop (cs gs : List String) (ls : List String) (t : Tm) : String :=
  chain ls "" [] false t
where
  chain (ls : List String) (pre : String) (reps : List (String × String)) (afterImp : Bool) :
      Tm → String
    -- (a type that the article binds: its name stands for the types of its elements)
    | .all (.kind n) b =>
      let v := typeName (varNames.getD ls.length "v")
      chain (v :: ls) (pre ++ "\\forall " ++ v ++ "\\in \\mathrm{Type},\\ ") ((Ty.tex (.tvar n), v) :: reps) false b
    | .all t b =>
      if ((Tm.all t b).pointwiseEq cs gs).isSome then finish ls pre reps afterImp (.all t b) else
      let v := varNames.getD ls.length "v"
      let (h, body) := binderHead cs gs ls (fun ls' u => u.texCore cs gs ls') t b
      chain (v :: ls) (pre ++ h) reps false body
    | .imp p q =>
      let h := p.texCore cs gs ls
      chain ls (pre ++ (if p.texPrec cs gs < 3 then "(" ++ h ++ ")" else h) ++ "\\Rightarrow ") reps true q
    | .lam t d b =>
      if !pre.isEmpty then finish ls pre reps afterImp (.lam t d b) else
      let v := varNames.getD ls.length "v"
      let dom := match d with | .tt => "" | d => "\\,[" ++ d.texCore cs gs (v :: ls) ++ "]"
      "(" ++ v ++ "\\in " ++ t.tex ++ dom ++ "\\mapsto " ++ Tm.texTop cs gs (v :: ls) b ++ ")"
    | t => finish ls pre reps afterImp t
  finish (ls : List String) (pre : String) (reps : List (String × String)) (afterImp : Bool) (t : Tm) :
      String :=
    let eqs := t.conjuncts
    let lines := eqs.map (·.texCore cs gs ls)
    let several := eqs.length ≥ 2 && eqs.all (fun e => match e with | .eq .. => true | _ => false) &&
      (lines.foldl (· + ·.length) 0) ≥ 60
    let s :=
      if several then
        let ind := if pre.isEmpty then "" else "\\quad "
        "\\begin{array}{l}" ++ (if pre.isEmpty then "" else trimComma pre ++ "\\\\") ++
          "\\land\\\\".intercalate (lines.map (ind ++ ·)) ++ "\\end{array}"
      else
        let c := t.texCore cs gs ls
        pre ++ (if afterImp && t.texPrec cs gs < 2 then "(" ++ c ++ ")" else c)
    reps.foldl (fun s (a, b) => s.replace a b) s
  /-- The binders and hypotheses on a line of their own end with a comma. -/
  trimComma (pre : String) : String :=
    if pre.endsWith ",\\ " then (pre.dropEnd 2).toString else pre

/-- How many variables a term binds one inside the other. -/
def Tm.depth : Tm → Nat
  | .lam _ d b => max d.depth b.depth + 1
  | .all _ b | .ex _ b | .the _ b => b.depth + 1
  | .app x y | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y | .and x y | .or x y | .imp x y | .iff x y
  | .guard x y => max x.depth y.depth
  | .neg x | .abs x | .powNat x _ | .not x => x.depth
  | .cases c v r => max c.depth (max v.depth r.depth)
  | _ => 0

/-- The reading of a term. The letters of its variables are not those of the definitions that it names (`x` for `Let $x=1$.`): the names begin at
the first letter from which on none is taken. -/
def Tm.tex (cs gs : List String) (ls : List String) (t : Tm) : String :=
  let taken := ((t.globs.map (gs.getD · "")).filter varNames.contains).eraseDups
  let free (s : Nat) : Bool := (List.range t.depth).all fun k => !taken.contains (varNames.getD (ls.length + s + k) "")
  let start := if taken.isEmpty then 0 else ((List.range varNames.length).find? free).getD 0
  t.eraseAt.texTop cs gs (ls ++ List.replicate start "?")

/-- A phrase as text: words separated by spaces, hyphens joined (`left-tail`). -/
def phraseText (ws : List Codes) : String :=
  let parts := ws.map Codes.toString
  (parts.zip ((none :: parts.map some).take parts.length)).foldl (fun acc (w, prev) =>
    if acc.isEmpty || w == "-" || prev == some "-" || w == "/" || prev == some "/" then acc ++ w else acc ++ " " ++ w) ""

/-- The abbreviation among the names of a definition (`LTD`, beside
`left-tail decreasing`): one short word, next to a name of several words. Words are
read in lower case, so it is set in capitals. -/
def abbreviation? (named : List (List Codes)) : Option String :=
  if named.any (·.length ≥ 2) then
    named.findSome? fun ws => match ws with
      | [w] => let s := Codes.toString w
        if s.length ≤ 6 then some (s.map Char.toUpper) else none
      | _ => none
  else none

/-- The symbol of each definition: its key, or for a definition named by a phrase
its abbreviation (`\operatorname{LTD}`), its word, or its phrase set as text. -/
def Doc.globNames (d : Doc) : List String :=
  (d.globs.zip (List.range d.globs.length)).map fun (g, i) =>
    if g.key.isEmpty then
      let named := (d.names.filter (·.2 == i)).map (·.1)
      match abbreviation? named, named.head? with
      | some a, _ => "\\operatorname{" ++ a ++ "}"
      | none, some [w] => "\\operatorname{" ++ Codes.toString w ++ "}"
      | none, some ws => "\\text{" ++ phraseText ws ++ "}"
      | none, none => s!"\\mathrm\{op}_\{{i}}"
    else Codes.toString g.key ++ (if g.family then familyMarkN (max g.indices 1) else "")

/-- A Lean-identifier name for a definition: from the phrase that introduced it
(`the transpose of $C$` gives `transpose`, the class of `bivariate copulas`
gives `copulas`), or else from its symbol (`\nu` gives `nu`). -/
def defNameRaw (d : Doc) (i : Nat) : String :=
  let g := (d.globs[i]?).getD default
  let key := Codes.toString g.key
  let clean (s : String) : String := String.ofList ((s.replace "*" "Star").toList.filter Char.isAlphanum)
  let phrase := (d.names.find? (·.2 == i)).map (·.1.map (fun w => clean (Codes.toString w)))
  let camel (ps : List String) : String := match ps with
    | [] => s!"def{i}"
    | p :: ps => String.join (p :: ps.map String.capitalize)
  if key.isEmpty then (phrase.map camel).getD s!"def{i}"
  -- (`x^+`, `x^-` of the article)
  else if phrase.isNone && key == "^+" then "plus" else if phrase.isNone && key == "^-" then "minus"
  else if key.startsWith "^" || key == "\\widehat" || key == "\\hat" || key == "\\overline" then
    match phrase with
    -- (not a word that only joins the name: `the reflections of $C$ in the first and in the
    -- second argument`)
    | some (w :: _) => if ["in", "of", "the", "and", "to", "for", "at", "on", "with", "by"].contains w then clean key else w
    | _ => clean key
  -- a decorated symbol: `\overline{\rho}` is `rhoBar`
  else if key.startsWith "\\overline{" || key.startsWith "\\bar{" then
    clean ((key.dropWhile (· != '{')).toString) ++ "Bar"
  else if key.startsWith "\\tilde{" then clean ((key.dropWhile (· != '{')).toString) ++ "Tilde"
  else if key.contains '{' then
    match phrase with
    | some ws@(_ :: _) => ws.getLast!
    | _ => clean key
  -- `\gamma^T` next to `\gamma_T`
  else if key.endsWith "^" then clean key ++ "Upper"
  -- `R_b^-`, `z_+`
  else if key.endsWith "^-" || key.endsWith "_-" then clean key ++ "Minus"
  else if key.endsWith "^+" || key.endsWith "_+" then clean key ++ "Plus"
  -- `T'` next to `T`
  else if key.endsWith "'" && d.globs.any (fun o => o.key == Math.markBase g.key) then clean key ++ "Prime"
  -- the family `M_r` next to the constant `M`
  else if g.family && d.globs.any (fun o => o.key == g.key && !o.family) then clean key ++ "Family"
  else clean key

/-- Names that `#leanify_article`, `#leanify_semantics` and `#leanify_certify`
declare in an article's namespace. -/
def reservedNames : List String :=
  ["G", "assembled", "b", "blocks", "bodyLine", "certificate", "claim", "claimCount", "claimRanks",
   "compiled", "definitionCount", "doc", "env", "envs", "envsEq", "finished", "lex", "lexSegmented",
   "macros", "mode", "model", "next", "paragraphs", "preamble", "ranAll", "ranChain", "rankedOk",
   "segFinished", "sentences", "sentencesRaw", "sentsSplit", "source", "sourceHash", "start", "t",
   "verifiedClaims", "vocab"]

/-- Prefixes of the numbered names they declare (`claim3`, `wellDefined0`, …). -/
def generatedPrefixes : List String :=
  ["claim", "meaningful", "obligation", "wellDefined", "welldef", "holds", "verified", "refuted", "lex",
   "defined", "proof", "refute"]

def isReservedName (n : String) : Bool :=
  reservedNames.contains n || generatedPrefixes.any fun p =>
    n.startsWith p && n.length > p.length && (n.drop p.length).all Char.isDigit

/-- The Lean name of definition `i`: its symbol, or its phrase, made unique by the
definition's index when an earlier definition has the same name. -/
def defName (d : Doc) (i : Nat) : String :=
  let n := defNameRaw d i
  let n := if (List.range i).any (fun j => defNameRaw d j == n) then s!"{n}{i}" else n
  -- a symbol whose name the commands use for themselves (`G`) gets a suffix
  if isReservedName n then n ++ "Def" else n

end Leanify
