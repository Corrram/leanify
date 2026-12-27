import Leanify.Check

/-! # Reading the article file and compiling it

`#leanify_article Foo "article.tex" "fnv1a64:…"` reads the article at elaboration
time, runs the compiler `compileArticle` on it and records the source and the result
as the literals `Foo.source` and `Foo.doc`. The compiler is an ordinary Lean function,
run by Lean's own evaluator: this takes about a second.

What is proved about an article is proved from `Foo.doc` by the kernel
(`#leanify_semantics`, `#leanify_certify`): every claim holds as Lean states it. That
`Foo.doc` is what `compileArticle` gives for `Foo.source` is, by default, the result of
that evaluation, as for any program. The audit removes Lean's evaluator from what is
trusted: with `set_option leanify.kernel true` (`leanify audit ARTICLE.tex` runs it),
every stage of the compilation is also added as a theorem `lhs = rhs` proved by
`Eq.refl`, which only Lean's kernel checks, by evaluating the compiler itself, and the
stages compose to
`Foo.compiled : compileArticle Foo.vocab Foo.source = some Foo.doc`.
`Foo.vocab` is the vocabulary that the command is given, with the notions that the
preamble of the article declares (`Foo.declared`; in the audit,
`Foo.declaredNotions` says that these are the notions of `Foo.source`).
The audit takes minutes and is meant for CI and for a final check, not for writing.

In the audit, the assembly (the compilation of the sentences) is certified in chunks of
sentences: `Foo.run{i} : compileAll Foo.envs Foo.cstate{i} Foo.sents{i} = Foo.cstate{i+1}`.
Each chunk is an independent kernel computation. The chunks start from the vocabulary as a
literal, `Foo.vocabValue`, which the kernel checks once against `Foo.vocab` (`Foo.vocabEq`):
the kernel keeps nothing from one step to the next, and would otherwise evaluate the vocabulary
again in every chunk. It is checked field by field, and a long list in the pieces from which it is
put together (`kernelFields`, `kernelPieces`), and a vocabulary of fields in the stages of
`Vocab.prepare`, each from the literal of the stage before. A vocabulary that a module has as a
checked literal (`#leanify_vocabulary`, `LeanifyAudited/Types.lean`) is not checked again where
that module is imported: the audit uses its theorem. -/
namespace Leanify
open Lean Elab Term Meta Command

def resolvePath (rel : String) : CoreM System.FilePath := do
  let file ← getFileName
  let dir := (System.FilePath.mk file).parent.getD "."
  pure (dir / rel)

/-- A list literal built from `List.cons`/`List.nil` (no elaboration of elements). -/
def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (Lean.mkConst ``List.nil [Level.zero]) ty)

def defineLiteral {α : Type} [ToExpr α] (n : Name) (val : α) : CommandElabM Unit := do
  let decl := Declaration.defnDecl
    { name := n, levelParams := [], type := toTypeExpr α, value := toExpr val,
      hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }
  liftCoreM (addDecl decl)

/-- Add `name : lhs = rhs` proved by `Eq.refl`: only Lean's kernel checks it
(by evaluating `lhs`); the elaborator is not involved. -/
def kernelRefl (n : Name) (ty lhs rhs : Expr) : CommandElabM Unit := do
  let u ← liftTermElabM do
    match ← Meta.inferType ty with
    | .sort u => pure (u.dec.getD Level.zero)
    | _ => pure Level.zero
  let eqTy := mkApp3 (Lean.mkConst ``Eq [Level.succ u]) ty lhs rhs
  let pf := mkApp2 (Lean.mkConst ``Eq.refl [Level.succ u]) ty rhs
  liftCoreM <| addDecl <| Declaration.thmDecl { name := n, levelParams := [], type := eqTy, value := pf }

/-- FNV-1a (64 bit) of the UTF-8 bytes of the article with CRLF normalized. -/
def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def sourcePin (contents : String) : String :=
  let h := (fnv1a64 (contents.replace "\r\n" "\n")).toNat
  let hex := String.ofList (Nat.toDigits 16 h)
  "fnv1a64:" ++ String.ofList (List.replicate (16 - hex.length) '0') ++ hex

/-- Elaborate a closed term from syntax. -/
def elabClosed (stx : Term) : CommandElabM (Expr × Expr) := liftTermElabM do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  pure (e, ← instantiateMVars (← Meta.inferType e))

/-- The identifier of an optional `with X` clause (an optional node holding the
keyword and the identifier). -/
def withClause (s : Syntax) : Option Syntax :=
  if s.getNumArgs == 2 then some s[1] else none

def kernelEq (n : Name) (lhs rhs : Term) : CommandElabM Unit := do
  let (l, ty) ← elabClosed lhs
  let (r, _) ← elabClosed rhs
  kernelRefl n ty l r

unsafe def evalVocabUnsafe (n : Name) : CoreM Vocab := evalConstCheck Vocab ``Vocab n

/-- The value of a vocabulary constant (evaluated at elaboration time). -/
@[implemented_by evalVocabUnsafe] opaque evalVocab (n : Name) : CoreM Vocab

/-- The vocabulary an article was compiled with: `Foo.vocab` is defined by
`#leanify_article` as the vocabulary constant it was given. -/
def articleVocab (ns : Name) : CoreM Vocab := do
  match (← getEnv).find? (ns ++ `vocab) with
  | some (.defnInfo v) =>
    match v.value with
    | .const n _ => evalVocab n
    | _ => evalVocab (ns ++ `vocab)
  | _ => throwError "{ns} has no compiled article (no {ns ++ `vocab})"

/-- The literal of a compiler state, with the vocabulary given by a constant
(so that the vocabulary is not repeated in every literal). -/
def cstateExpr (vocab : Expr) (c : CState) : Expr :=
  let withFirst (e first : Expr) : Expr := match e.getAppFn, e.getAppArgs with
    | f, args => if h : 0 < args.size then mkAppN f (args.set 0 first) else e
  -- (`toExpr` of the whole state: a new field of `CState` or of `St` is in it without a change here)
  withFirst (toExpr { c with st := {} }) (withFirst (toExpr { c.st with vocab := {} }) vocab)

def defineExpr (n : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val,
      hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }

/-- The literals of an audit: each subterm once in memory (`shareCommon`; the vocabulary has ten
times as many without it, and the kernel compares two of them by their address), and the constants
that stand for the literals of lists and structures so far. `values` has for such a constant a
term that Lean's evaluator can run (the constants of an audit are not compiled): the one whose
value the literal is. -/
structure Literals where
  shared : ShareCommon.State ShareCommon.objectFactory := default
  names : Std.HashMap ExprStructEq Name := {}
  values : Std.HashMap Name Expr := {}
  /-- Long lists are checked in the pieces that they are put together from (`kernelPieces`). Not
  those of a selection of many fields (`kernelSelected`). -/
  pieces : Bool := true

/-- `e` with the constants of the audit replaced by terms that Lean's evaluator can run. -/
def Literals.runnable (l : Literals) (e : Expr) : Expr :=
  e.replace fun | .const c _ => l.values[c]? | _ => none

/-- `e` with each of its subterms once in memory, also those of the literals before it. -/
def share (L : IO.Ref Literals) (e : Expr) : CommandElabM Expr :=
  L.modifyGet fun l =>
    let (e, s) := l.shared.shareCommon (ShareCommon.shareCommon' e)
    (e, { l with shared := s })

/-- The literal `val` as the constant `n`. A literal that a constant before stands for is not
written again: `n` is that constant. Whether it was. -/
def defineOnce (L : IO.Ref Literals) (n : Name) (ty val : Expr) : CommandElabM Bool := do
  match (← L.get).names[ExprStructEq.mk val]? with
  | some m => defineExpr n ty (Lean.mkConst m); pure true
  | none =>
    defineExpr n ty val
    L.modify fun l => { l with names := l.names.insert ⟨val⟩ n }
    pure false

/-- The structures of a vocabulary whose fields are constants of their own in an audit. -/
def vocabStructures : List Name :=
  [``Vocab, ``Generic, ``GenericInfo, ``GenericParts, ``GenericPart, ``GenericPhrases, ``VocabIndex]

attribute [ext] GenericInfo GenericPart GenericParts GenericPhrases Generic VocabIndex Vocab

/-- A list from a place on, from its next `k` values and the list after them (`kernelList`). -/
theorem dropEq {α : Type} {l p r n : List α} {i k : Nat} (h₁ : (l.drop i).take k = p)
    (h₂ : l.drop (i + k) = r) (h₃ : p ++ r = n) : l.drop i = n := by
  rw [← h₃, ← h₁, ← h₂, ← List.drop_drop, List.take_append_drop]

theorem dropZeroEq {α : Type} {l n : List α} (h : l.drop 0 = n) : l = n := h

/-- The literal of a list of type `ty` with the values `xs` as the constant `n`, and `n.eq : lhs =
n`, where the kernel evaluates `size` values of `lhs` in a step. -/
def kernelList (size : Nat) (n : Name) (lhs ty α : Expr) (xs : List Expr)
    (step : Name → CommandElabM Unit → CommandElabM Unit) : CommandElabM Unit := do
  defineExpr n ty (listExpr α xs)
  let parts := (xs.length + size - 1) / size
  let app (f : Name) (args : Array Expr) : Expr := mkAppN (Lean.mkConst f [Level.zero]) (#[α] ++ args)
  let nat (k : Nat) : Expr := mkRawNatLit k
  let from_ (i : Nat) : Expr := app ``List.drop #[nat i, lhs]
  let rest (j : Nat) : Name := if j == 0 then n else n ++ .mkSimple s!"from{j}"
  let addEq (n : Name) (l r pf : Expr) : CommandElabM Unit := liftCoreM <| addDecl <| Declaration.thmDecl
    { name := n, levelParams := [], type := mkApp3 (Lean.mkConst ``Eq [Level.one]) ty l r, value := pf }
  let last := parts - 1
  defineExpr (rest last) ty (listExpr α (xs.drop (last * size)))
  step (n ++ .mkSimple s!"part{last}") <| kernelRefl (rest last ++ `dropEq) ty (from_ (last * size)) (Lean.mkConst (rest last))
  for k in [0:last] do
    let j := last - 1 - k
    let i := j * size
    let part := n ++ .mkSimple s!"part{j}"
    defineExpr part ty (listExpr α ((xs.drop i).take size))
    unless j == 0 do defineExpr (rest j) ty (listExpr α (xs.drop i))
    step part <| kernelRefl (part ++ `eq) ty (app ``List.take #[nat size, from_ i]) (Lean.mkConst part)
    let joined := mkAppN (Lean.mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]) #[ty, ty, ty,
      mkApp2 (Lean.mkConst ``instHAppendOfAppend [Level.zero]) ty (mkApp (Lean.mkConst ``List.instAppend [Level.zero]) α),
      Lean.mkConst part, Lean.mkConst (rest (j + 1))]
    kernelRefl (part ++ `joined) ty joined (Lean.mkConst (rest j))
    addEq (rest j ++ `dropEq) (from_ i) (Lean.mkConst (rest j)) <| mkAppN (Lean.mkConst ``dropEq)
      #[α, lhs, Lean.mkConst part, Lean.mkConst (rest (j + 1)), Lean.mkConst (rest j), nat i, nat size,
        Lean.mkConst (part ++ `eq), Lean.mkConst (rest (j + 1) ++ `dropEq), Lean.mkConst (part ++ `joined)]
  addEq (n ++ `eq) lhs (Lean.mkConst n) <|
    mkAppN (Lean.mkConst ``dropZeroEq) #[α, lhs, Lean.mkConst n, Lean.mkConst (n ++ `dropEq)]

/-! ### Long lists in pieces

A long list of the vocabulary is an append of many (`SegA1.mods ++ … ++ modsJF21`), or a map or
a filter of such a list. The kernel has no short way to its `i`-th entry: it walks every append
from the start, for the first entries through as many as there are lists. So a list is checked piece
by piece, each piece a step that evaluates this piece alone, and lemmas put the pieces together
(`kernelPieces`): the cost grows with the entries, and not with the entries times the lists. -/

/-- A list `e` before the list `r` is `x`, where `e` is `a ++ b`. -/
theorem piecesAppend {α : Type} {e a b r x y : List α} (h : e = a ++ b) (hb : b ++ r = y) (ha : a ++ y = x) :
    e ++ r = x := by rw [h, List.append_assoc, hb, ha]

theorem piecesEnd {α : Type} {e x : List α} (h : e ++ [] = x) : e = x := by rw [← h, List.append_nil]

theorem mapPieces {α β : Type} (f : α → β) (a b : List α) : (a ++ b).map f = a.map f ++ b.map f := List.map_append

theorem filterPieces {α : Type} (p : α → Bool) (a b : List α) : (a ++ b).filter p = a.filter p ++ b.filter p :=
  List.filter_append a b

theorem zipPieces {α β : Type} {a a' : List α} {b b' : List β} {k : Nat} (h : a.length = k) (h' : b.length = k) :
    (a ++ a').zip (b ++ b') = a.zip b ++ a'.zip b' := List.zip_append (h.trans h'.symm)

theorem lengthPieces {α : Type} {a b : List α} {m n : Nat}
    (ha : a.length = m) (hb : b.length = n) : (a ++ b).length = m + n := by
  rw [List.length_append, ha, hb]

theorem rangeLiteral {n k : Nat} (h : n = k) : List.range n = List.range' 0 k ++ [] := by
  rw [h, List.range_eq_range', List.append_nil]

theorem rangePieces (s m n : Nat) : List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  simp

theorem zipIdxPieces {α : Type} {a b : List α} {s k : Nat} (h : a.length = k) :
    (a ++ b).zipIdx s = a.zipIdx s ++ b.zipIdx (s + k) := by rw [List.zipIdx_append, h]

theorem zipIdxLiteral {α : Type} {l x : List α} {s : Nat} (h : l = x) : l.zipIdx s = x.zipIdx s ++ [] := by
  rw [h, List.append_nil]

/-- A function of lists that takes an append to the append of its values: `map f`, `filter p`. -/
structure PieceMap where
  dom : Expr
  cod : Expr
  /-- `List.map` (else `List.filter`). -/
  isMap : Bool
  fn : Expr
  deriving Inhabited

def PieceMap.app (m : PieceMap) (e : Expr) : Expr :=
  if m.isMap then mkApp4 (Lean.mkConst ``List.map [Level.zero, Level.zero]) m.dom m.cod m.fn e
  else mkApp3 (Lean.mkConst ``List.filter [Level.zero]) m.dom m.fn e

/-- `m (a ++ b) = m a ++ m b`. -/
def PieceMap.hom (m : PieceMap) (a b : Expr) : Expr :=
  if m.isMap then mkAppN (Lean.mkConst ``mapPieces) #[m.dom, m.cod, m.fn, a, b]
  else mkAppN (Lean.mkConst ``filterPieces) #[m.dom, m.fn, a, b]

def listTy (α : Expr) : Expr := mkApp (Lean.mkConst ``List [Level.zero]) α

def appendE (α a b : Expr) : Expr :=
  mkAppN (Lean.mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]) #[listTy α, listTy α, listTy α,
    mkApp2 (Lean.mkConst ``instHAppendOfAppend [Level.zero]) (listTy α) (mkApp (Lean.mkConst ``List.instAppend [Level.zero]) α), a, b]

/-- The maps `ms`, the innermost first, applied to `e`. -/
def applyMaps (ms : List PieceMap) (e : Expr) : Expr := ms.foldl (fun e m => m.app e) e

/-- How a list is made of pieces. -/
inductive Pieces where
  /-- `applyMaps ms e`, where `e : List α` has `count` values (`none`: to be computed). It stands in
  the list `root`, after the pieces before it with the same root. -/
  | piece (ms : List PieceMap) (α root e : Expr) (count : Option Nat)
  /-- `applyMaps ms e`, where `pf : e = a ++ b` (`none`: by evaluation). -/
  | app (ms : List PieceMap) (α e a b : Expr) (pf : Option Expr) (left right : Pieces)
  deriving Inhabited

/-- The first (at most) `k` values of a list that is written out, through the constants that stand
for its rest, and the rest. -/
partial def takeCells (α : Expr) : Nat → Expr → MetaM (List Expr × Expr)
  | 0, e => pure ([], e)
  | k + 1, e => do
    match e.getAppFnArgs with
    | (``List.cons, #[_, x, t]) => let (xs, r) ← takeCells α k t; pure (x :: xs, r)
    | (``List.nil, _) => pure ([], e)
    | _ => match ← unfoldDefinition? e with
      | some e' => takeCells α (k + 1) e'
      | none => pure ([], e)

/-- One step of the evaluation of a list: a field of a structure, or a definition (not one of the
functions of lists) unfolded. -/
def stepList? (e : Expr) : MetaM (Option Expr) := do
  let e' := e.headBeta
  if e' != e then return some e'
  let e ← whnfCore e
  if e != e' then return some e
  let .const f _ := e.getAppFn | return none
  if (`List).isPrefixOf f then return none
  if let some info ← getProjectionFnInfo? f then
    if e.getAppNumArgs == info.numParams + 1 then
      let s ← whnf e.appArg!
      if let .const c _ := s.getAppFn then
        if let some (.ctorInfo ci) := (← getEnv).find? c then
          if s.getAppNumArgs == ci.numParams + ci.numFields then return some s.getAppArgs[ci.numParams + info.i]!
      return none
  unfoldDefinition? e

/-- The value of the list `e : List α` as a literal, computed by Lean's evaluator. -/
def listValue (α e : Expr) : MetaM (Array Expr) := do
  let toE ← mkAppM ``ToExpr.toExpr #[e]
  let v ← unsafe Meta.evalExpr Expr (Lean.mkConst ``Expr) toE
  let some (_, xs) := v.listLit? | throwError "{α}: no list literal"
  pure xs.toArray

/-- Prove the length of a concatenated table from the lengths of its literal
blocks. Reducing the length of the entire append in a single reflexivity
check keeps the intermediate lists in the kernel's reduction cache. -/
partial def tableLength? (α e : Expr) : MetaM (Option (Nat × Expr)) := do
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) | (``List.append, #[_, a, b]) =>
    let some (m, ha) ← tableLength? α a | return none
    let some (n, hb) ← tableLength? α b | return none
    return some (m + n, mkAppN (Lean.mkConst ``lengthPieces) #[α, a, b, mkRawNatLit m, mkRawNatLit n, ha, hb])
  | (``List.cons, _) | (``List.nil, _) =>
    -- Lean inserts let bindings in long literals. Expose one cell at a time.
    let mut tail := e
    let mut k := 0
    while !tail.isAppOf ``List.nil do
      if tail.isAppOf ``List.cons then
        k := k + 1
        tail := tail.appArg!
      else
        let some t ← stepList? tail | return none
        tail := t
    return some (k, mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) (mkRawNatLit k))
  | _ =>
    let some e' ← stepList? e | return none
    tableLength? α e'

/-- The pieces of the list `applyMaps ms e`, where a piece has at most `size` values of `e`.
`literal l` gives, for a list `l : List α`, the constant of its literal and the equation. -/
partial def piecesOf (l₀ : Literals) (literal : Expr → Expr → CommandElabM (Option (Expr × Expr))) (size : Nat)
    (ms : List PieceMap) (α root e : Expr) : CommandElabM Pieces := do
  let pieces := piecesOf l₀ literal size
  let piece (e : Expr) (c : Option Nat) : Pieces := .piece ms α root e c
  let nil := listExpr α []
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return .app ms α e a b none (← pieces ms α root a) (← pieces ms α root b)
  | (``List.append, #[_, a, b]) => return .app ms α e a b none (← pieces ms α root a) (← pieces ms α root b)
  | (``List.map, #[β, _, f, l]) => pieces ({ dom := β, cod := α, isMap := true, fn := f } :: ms) β l l
  | (``List.filter, #[_, p, l]) => pieces ({ dom := α, cod := α, isMap := false, fn := p } :: ms) α l l
  | (``List.nil, _) => return piece e (some 0)
  | (``List.cons, _) =>
    let (xs, r) ← liftTermElabM <| takeCells α size e
    if r.isAppOf ``List.nil then return piece e (some xs.length)
    let a := listExpr α xs
    return .app ms α e a r none (piece a (some xs.length)) (← pieces ms α root r)
  | (``List.range, #[n]) =>
    let k ← liftTermElabM <| unsafe Meta.evalExpr Nat (Lean.mkConst ``Nat) (l₀.runnable n)
    let r := mkApp3 (Lean.mkConst ``List.range') (mkRawNatLit 0) (mkRawNatLit k) (mkRawNatLit 1)
    let mut h := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) (mkRawNatLit k)
    if n.isAppOfArity ``List.length 2 then
      if let some (_, pf) ← liftTermElabM <| tableLength? n.appFn!.appArg! n.appArg! then
        h := pf
    let pf := mkApp3 (Lean.mkConst ``rangeLiteral) n (mkRawNatLit k) h
    -- Each range block rebuilds the same lookup tree in the kernel. A
    -- block of indices is much cheaper than the same number of entries.
    let block := max size 4000
    return .app ms α e r nil (some pf) (← piecesOf l₀ literal block ms α root r) (piece nil (some 0))
  | (``List.range', #[.lit (.natVal s), .lit (.natVal k), o]) =>
    if k ≤ size then return piece e (some k)
    let r (s k : Nat) : Expr := mkApp3 (Lean.mkConst ``List.range') (mkRawNatLit s) (mkRawNatLit k) o
    let pf := mkApp3 (Lean.mkConst ``rangePieces) (mkRawNatLit s) (mkRawNatLit size) (mkRawNatLit (k - size))
    return .app ms α e (r s size) (r (s + size) (k - size)) (some pf) (piece (r s size) (some size))
      (← pieces ms α root (r (s + size) (k - size)))
  | (``List.zip, #[β, γ, a, b]) =>
    let (xs, a') ← liftTermElabM <| takeCells β size a
    let (ys, b') ← liftTermElabM <| takeCells γ size b
    if xs.length != ys.length || xs.isEmpty then return piece e none
    if a'.isAppOf ``List.nil then return piece e (some xs.length)
    let zip (a b : Expr) : Expr := mkApp4 (Lean.mkConst ``List.zip [Level.zero, Level.zero]) β γ a b
    let a₀ := listExpr β xs; let b₀ := listExpr γ ys
    let k := mkRawNatLit xs.length
    let refl := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) k
    let pf := mkAppN (Lean.mkConst ``zipPieces) #[β, γ, a₀, a', b₀, b', k, refl, refl]
    return .app ms α e (zip a₀ b₀) (zip a' b') (some pf) (piece (zip a₀ b₀) (some xs.length)) (← pieces ms α root (zip a' b'))
  | (``List.zipIdx, #[β, l, .lit (.natVal s)]) =>
    let zip (a : Expr) (s : Nat) : Expr := mkApp3 (Lean.mkConst ``List.zipIdx [Level.zero]) β a (mkRawNatLit s)
    let (xs, l') ← liftTermElabM <| takeCells β size l
    if xs.length == size || l'.isAppOf ``List.nil then
      if l'.isAppOf ``List.nil then return piece e (some xs.length)
      let a₀ := listExpr β xs
      let refl := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) (mkRawNatLit size)
      let pf := mkAppN (Lean.mkConst ``zipIdxPieces) #[β, a₀, l', mkRawNatLit s, mkRawNatLit size, refl]
      return .app ms α e (zip a₀ s) (zip l' (s + size)) (some pf) (piece (zip a₀ s) (some size))
        (← pieces ms α root (zip l' (s + size)))
    -- (a list that is not written out: its literal first)
    let some (x, h) ← literal β l | return piece e none
    let pf := mkAppN (Lean.mkConst ``zipIdxLiteral) #[β, l, x, mkRawNatLit s, h]
    return .app ms α e (zip x s) nil (some pf) (← pieces ms α root (zip x s)) (piece nil (some 0))
  | (``List.zipIdx, #[β, l, s]) =>
    let k ← liftTermElabM <| unsafe Meta.evalExpr Nat (Lean.mkConst ``Nat) (l₀.runnable s)
    pieces ms α root (mkApp3 (Lean.mkConst ``List.zipIdx [Level.zero]) β l (mkRawNatLit k))
  | _ => match ← liftTermElabM <| stepList? e with
    | some e' => pieces ms α root e'
    | none => return piece e none

/-- The pieces in order: the maps, the type, the root, the list and its count. -/
def Pieces.leaves : Pieces → Array (List PieceMap × Expr × Expr × Expr × Option Nat)
  | .piece ms α root e c => #[(ms, α, root, e, c)]
  | .app _ _ _ _ _ _ l r => l.leaves ++ r.leaves

/-- How many values each of the pieces has after its maps. Lean's evaluator computes what is not
counted: the length of a list that is not written out, and for a list with a filter how many values
each of its values gives. (What it says is not trusted: the kernel checks the values of each piece.) -/
def countPieces (l : Literals) (ps : Array (List PieceMap × Expr × Expr × Expr × Option Nat)) : MetaM (Array Nat) := do
  let nat := Lean.mkConst ``Nat
  let len (α e : Expr) : Expr := mkApp2 (Lean.mkConst ``List.length [Level.zero]) α e
  let evalNats (es : Array Expr) (ty : Expr) : MetaM (Array (List Nat)) := do
    if es.isEmpty then return #[]
    let v ← unsafe Meta.evalExpr (List (List Nat)) (listTy (listTy nat)) (l.runnable (listExpr ty es.toList))
    pure v.toArray
  let lens ← evalNats ((ps.filter (·.2.2.2.2.isNone)).map fun (_, α, _, e, _) => listExpr nat [len α e]) (listTy nat)
  let filtered (ms : List PieceMap) : Bool := ms.any (!·.isMap)
  -- the lists with filters, each once
  let mut roots : Array (Expr × Expr) := #[]
  for (ms, α, root, _, _) in ps do
    if filtered ms && !(roots.any fun r => r.1 == applyMaps ms root) then
      let cod := (ms.getLast?.map (·.cod)).getD α
      let one ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (len cod (applyMaps ms (listExpr α [x])))
      roots := roots.push (applyMaps ms root, mkApp4 (Lean.mkConst ``List.map [Level.zero, Level.zero]) α nat one root)
  let mut given := (← evalNats (roots.map (·.2)) (listTy nat)).map (·.toArray)
  let mut lens := lens.toList
  let mut at_ : Array Nat := roots.map fun _ => 0
  let mut out := #[]
  for (ms, _, root, _, c) in ps do
    let mut k := c.getD 0
    if c.isNone then
      k := (lens.headD []).headD 0
      lens := lens.tail
    if let some j := roots.findIdx? fun r => r.1 == applyMaps ms root then
      let i := at_[j]!
      out := out.push ((given[j]!.extract i (i + k)).foldl (· + ·) 0)
      at_ := at_.set! j (i + k)
    else out := out.push k
  pure out

/-- The literal of the list `lhs : List α` with the values `xs` as the constant `n`, and
`n.eq : lhs = n`, where the kernel evaluates a piece of the list in a step (`piecesOf`). `false`:
the list does not come apart into pieces, and nothing is added. -/
partial def kernelPieces (L : IO.Ref Literals) (size : Nat) (n : Name) (lhs α : Expr) (xs : Array Expr)
    (step : Name → CommandElabM Unit → CommandElabM Unit) : CommandElabM Bool := do
  let ty := listTy α
  let l₀ ← L.get
  let literal (β l : Expr) : CommandElabM (Option (Expr × Expr)) := do
    let m := n ++ `list
    if (← getEnv).contains m then return none
    L.modify fun l₁ => { l₁ with values := l₁.values.insert m (l₀.runnable l) }
    if ← kernelPieces L size m l β (← liftTermElabM <| listValue β (l₀.runnable l)) step then
      return some (Lean.mkConst m, Lean.mkConst (m ++ `eq))
    return none
  let tree ← piecesOf l₀ literal size [] α lhs lhs
  let leaves := tree.leaves
  if leaves.size ≤ 1 then return false
  let counts ← liftTermElabM <| countPieces l₀ leaves
  unless counts.foldl (· + ·) 0 == xs.size do
    throwError "{n}: the pieces have {counts.foldl (· + ·) 0} values, the list has {xs.size}"
  let run := l₀.runnable lhs
  let ((x, pf), _) ← ((go run counts tree (listExpr α [])).run (leaves.size, xs.size))
  defineExpr n ty x
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := n ++ `eq, levelParams := [], type := mkApp3 (Lean.mkConst ``Eq [Level.one]) ty lhs (Lean.mkConst n)
      value := mkApp4 (Lean.mkConst ``piecesEnd) α lhs (Lean.mkConst n) pf }
  return true
where
  /-- The literal of the pieces `t` before the literal `r`, and the proof of `t ++ r = literal`, from
  the last piece on (the state: the number of pieces and of values that are left). -/
  go (run : Expr) (counts : Array Nat) (t : Pieces) (r : Expr) : StateT (Nat × Nat) CommandElabM (Expr × Expr) := do
    match t with
    | .piece ms _ _ e _ =>
      let (k, i) ← get
      let c := counts[k - 1]!
      set (k - 1, i - c)
      let name := n ++ .mkSimple s!"piece{k - 1}"
      let x ← if c == 0 then pure r else do
        let rest := mkApp3 (Lean.mkConst ``List.drop [Level.zero]) α (mkRawNatLit (i - c)) run
        L.modify fun l => { l with values := l.values.insert name rest }
        defineExpr name (listTy α)
          ((xs.extract (i - c) i).foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) α x acc) r)
        pure (Lean.mkConst name)
      step name <| kernelRefl (name ++ `eq) (listTy α) (appendE α (applyMaps ms e) r) x
      pure (x, Lean.mkConst (name ++ `eq))
    | .app ms β e a b pf left right =>
      let (y, hb) ← go run counts right r
      let (x, ha) ← go run counts left y
      -- `applyMaps ms (a ++ b) = applyMaps ms a ++ applyMaps ms b`
      let h := pf.getD (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (listTy β) (appendE β a b))
      let (a', b', h) ← ms.foldlM (init := (a, b, h)) fun (a, b, h) m => liftTermElabM do
        let f ← withLocalDeclD `l (listTy m.dom) fun l => mkLambdaFVars #[l] (m.app l)
        pure (m.app a, m.app b, ← mkEqTrans (← mkCongrArg f h) (m.hom a b))
      pure (x, mkAppN (Lean.mkConst ``piecesAppend) #[α, applyMaps ms e, a', b', r, x, y, h, hb, ha])

/-- The literal `val` as the constant `n`, and `n.eq : lhs = n`, which the kernel checks by
evaluating `lhs`. Where `val` is a structure of `vocabStructures` (or `some` of one), each of its
fields is a constant of its own and its equation a step of its own, and a long list is checked in
parts (`kernelList`): the kernel keeps nothing from one step to the next, so its memory is that of
the costliest step and not of them all. -/
partial def kernelFields (L : IO.Ref Literals) (n : Name) (lhs val : Expr)
    (step : Name → CommandElabM Unit → CommandElabM Unit) : CommandElabM Unit := do
  L.modify fun l => { l with values := l.values.insert n (l.runnable lhs) }
  let ty ← liftTermElabM <| Meta.inferType val
  let addThm (n : Name) (lhs rhs pf : Expr) : CommandElabM Unit := do
    let eqTy ← liftTermElabM <| mkEq lhs rhs
    liftCoreM <| addDecl <| Declaration.thmDecl { name := n, levelParams := [], type := eqTy, value := pf }
  match val.getAppFn.constName?, val.getAppArgs with
  | some ``Option.some, #[α, a] =>
    if α.constName?.any vocabStructures.contains then
      -- (`lhs = some x` for the `x` that `lhs` has, then `x` by its fields)
      let dflt ← liftTermElabM <| mkDefault α
      let inner := mkApp3 (Lean.mkConst ``Option.getD [Level.zero]) α lhs dflt
      let some' (e : Expr) : Expr := mkApp2 (Lean.mkConst ``Option.some [Level.zero]) α e
      step n <| kernelRefl (n ++ `isSome) ty lhs (some' inner)
      kernelFields L (n ++ `val) inner a step
      defineExpr n ty (some' (Lean.mkConst (n ++ `val)))
      let pf ← liftTermElabM do
        mkEqTrans (Lean.mkConst (n ++ `isSome)) (← mkCongrArg (mkApp (Lean.mkConst ``Option.some [Level.zero]) α) (Lean.mkConst (n ++ `val ++ `eq)))
      addThm (n ++ `eq) lhs (Lean.mkConst n) pf
      return
  | _, args =>
    if let some s := ty.constName? then
      if vocabStructures.contains s then
        let fields := getStructureFields (← getEnv) s
        unless args.size == fields.size do throwError "{n}: the literal of the structure {s} is expected"
        for f in fields, a in args do
          kernelFields L (n ++ f) (mkApp (Lean.mkConst (s ++ f)) lhs) a step
        defineExpr n ty (mkAppN val.getAppFn (fields.map fun f => Lean.mkConst (n ++ f)))
        addThm (n ++ `eq) lhs (Lean.mkConst n)
          (mkAppN (mkApp2 (Lean.mkConst (s ++ `ext)) lhs (Lean.mkConst n)) (fields.map fun f => Lean.mkConst (n ++ f ++ `eq)))
        return
  -- (a literal that a step before has checked: the constant of that step)
  if ty.isAppOfArity ``List 1 && !(← L.get).names.contains ⟨val⟩ then
    if let some (α, xs) := val.listLit? then
      -- The constructor groups share the filters in Generic.partsOf.
      -- Keep the whole index in one kernel check so the shared searches
      -- are reduced once. Splitting it repeats them for every group.
      let pairs := α.isAppOf ``Prod && α.appArg!.isConstOf ``GenericPart
      if !pairs && (← L.get).pieces && xs.length > 100 then
        if ← kernelPieces L 500 n lhs α xs.toArray step then
          L.modify fun l => { l with names := l.names.insert ⟨val⟩ n }
          return
      if !pairs && xs.length > 1000 then
        L.modify fun l => { l with names := l.names.insert ⟨val⟩ n }
        kernelList 700 n lhs ty α xs step
        return
  discard <| defineOnce L n ty val
  step n <| kernelRefl (n ++ `eq) ty lhs (Lean.mkConst n)

/-- The literal `val` as the constant `n`, where each field of a structure of `vocabStructures` is a
constant of its own. -/
partial def defineFields (L : IO.Ref Literals) (n : Name) (val : Expr) : CommandElabM Unit := do
  let ty ← liftTermElabM <| Meta.inferType val
  match val.getAppFn.constName?, val.getAppArgs with
  | some ``Option.some, #[α, a] =>
    if α.constName?.any vocabStructures.contains then
      defineFields L (n ++ `val) a
      defineExpr n ty (mkApp2 (Lean.mkConst ``Option.some [Level.zero]) α (Lean.mkConst (n ++ `val)))
      return
  | _, args =>
    if let some s := ty.constName? then
      if vocabStructures.contains s then
        let fields := getStructureFields (← getEnv) s
        unless args.size == fields.size do throwError "{n}: the literal of the structure {s} is expected"
        for f in fields, a in args do defineFields L (n ++ f) a
        defineExpr n ty (mkAppN val.getAppFn (fields.map fun f => Lean.mkConst (n ++ f)))
        return
  discard <| defineOnce L n ty val

/-- The values of a list literal, through the constants that stand for its rest (`kernelPieces`);
`none` for any other term. -/
partial def literalCells (env : Environment) (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``List.cons _, #[_, x, t] => literalCells env t (acc.push x)
  | .const ``List.nil _, #[_] => some acc
  | .const c _, #[] => match env.find? c with
    | some (.defnInfo d) => literalCells env d.value acc
    | _ => none
  | _, _ => none

/-- The literal of the vocabulary of a compiler state as the constant `n`: the one of the state
before, `m`, with the fields that have more entries now (`added`, `Vocab.entriesAfter`) written
again. A step then reads every vocabulary as it stands, and does not put together again what the
steps before it have added. -/
def defineNext (L : IO.Ref Literals) (n m : Name) (V added : Vocab) : CommandElabM Unit := do
  let fields := getStructureFields (← getEnv) ``Vocab
  let some (.defnInfo d) := (← getEnv).find? m | throwError "{m} is not defined"
  let mut args := d.value.getAppArgs
  let lists : List (Name × Bool × Expr × (Unit → Expr)) := [
    (`adjectives, added.adjectives.isEmpty, toExpr added.adjectives, fun _ => toExpr V.adjectives),
    (`nouns, added.nouns.isEmpty, toExpr added.nouns, fun _ => toExpr V.nouns),
    (`mods, added.mods.isEmpty, toExpr added.mods, fun _ => toExpr V.mods),
    (`notions, added.notions.isEmpty, toExpr added.notions, fun _ => toExpr V.notions),
    (`methods, added.methods.isEmpty, toExpr added.methods, fun _ => toExpr V.methods),
    (`methodTys, added.methodTys.isEmpty, toExpr added.methodTys, fun _ => toExpr V.methodTys),
    (`symbols, added.symbols.isEmpty, toExpr added.symbols, fun _ => toExpr V.symbols),
    (`globNeeds, added.globNeeds.isEmpty, toExpr added.globNeeds, fun _ => toExpr V.globNeeds),
    (`tyClasses, added.tyClasses.isEmpty, toExpr added.tyClasses, fun _ => toExpr V.tyClasses)]
  for (f, none_, more, all) in lists do
    unless none_ do
      let some i := fields.findIdx? (· == f) | throwError "no field {f}"
      let some (α, xs) := more.listLit? | throwError "{n}: no list"
      -- (the entries before are those of the literal before: the same terms in memory, and what the
      -- sentence adds is all that is written)
      let e := match literalCells (← getEnv) args[i]! with
        | some ys => listExpr α (ys.toList ++ xs)
        | none => all ()
      defineExpr (n ++ f) (listTy α) e
      args := args.set! i (Lean.mkConst (n ++ f))
  unless added.generic == {} do
    let some i := fields.findIdx? (· == `generic) | throwError "no field generic"
    defineFields L (n ++ `generic) (← share L (toExpr V.generic))
    args := args.set! i (Lean.mkConst (n ++ `generic))
  defineExpr n (Lean.mkConst ``Vocab) (mkAppN d.value.getAppFn args)

/-- For `sel`, `Fields.selected ["f"]`, where `f` is a field that builds on no other: the
vocabulary of the field after the core, and the proof that `sel` is this one (`Fields.selected_one`). -/
def selectedAlone? (sel : Expr) : MetaM (Option (Expr × Expr)) := do
  let fields : Name := `Leanify ++ `Fields
  let some (_, [f]) := sel.appArg!.listLit? | return none
  let .lit (.strVal name) := f | return none
  let some (.defnInfo all) := (← getEnv).find? (fields ++ `all) | return none
  let some (_, entries) := all.value.listLit? | return none
  let some e := entries.find? fun e => e.isAppOfArity ``Prod.mk 4 && e.appFn!.appArg! == f | return none
  let isAlone := mkApp (Lean.mkConst (fields ++ `alone)) f
  unless ← unsafe Meta.evalExpr Bool (Lean.mkConst ``Bool) isAlone do return none
  let W := e.appArg!
  let c := toExpr (name.toList.map Char.toNat)
  let refl (α a : Expr) : Expr := mkApp2 (Lean.mkConst ``Eq.refl [.one]) α a
  let V := mkApp (Lean.mkConst (`Leanify ++ `Vocab.afterCore)) (mkApp2 (Lean.mkConst ``Vocab.tag) c W)
  let some' := mkApp2 (Lean.mkConst ``Option.some [.zero]) (Lean.mkConst ``Vocab) W
  return some (V, mkAppN (Lean.mkConst (fields ++ `selected_one)) #[f, c, W,
    refl (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
    refl (mkApp (Lean.mkConst ``Option [.zero]) (Lean.mkConst ``Vocab)) some',
    refl (toTypeExpr Codes) c])

/-! ### A selection of some fields, stage by stage

The entries of a field are renumbered by the size of the vocabulary before it (`Vocab.append`:
`V.consts.length`), and the lists of names before it are padded to that size. The kernel keeps nothing
from one step to the next: it counts the constants before in every step with such an entry. After the
field `types` they are 33,741, in a chain of appends, and each of these steps took eight to twelve
minutes and up to 48 GB. So the fields after many constants are placed after the *literal* of the
vocabulary before them (`kernelPlaces`): a step then takes half a minute at most and 14 GB. -/

theorem foldlPart {α β : Type} {g : β → α → β} {a b c : β} {l xs ys : List α} (h : l = xs ++ ys)
    (hx : xs.foldl g a = b) (hy : ys.foldl g b = c) : l.foldl g a = c := by
  rw [h, List.foldl_append, hx, hy]

/-- The first part of the pair that a fold gives, for a list that is `l'`. -/
theorem foldlFst {α β γ : Type} {g : β × γ → α → β × γ} {a : β × γ} {l l' : List α} {v : β}
    (h : l = l') (hv : (l'.foldl g a).1 = v) : (l.foldl g a).1 = v := by rw [h, hv]

theorem pairEq {β γ : Type} {q : β × γ} {v : β} {p : γ} (h : q.1 = v) (h' : q.2 = p) : q = (v, p) := by
  rw [← h, ← h']

theorem fstEq {β γ : Type} {q : β × γ} {v : β} {p : γ} (h : q = (v, p)) : q.1 = v := by rw [h]

/-- The fields `names` of a selection in the stages of `kernelPlaces`: a stage ends where it has added
more than a thousand constants. `size k` is the number of constants of the first `k` fields. -/
def placeStages (size : Nat → Nat) (names : List String) : List (List String) :=
  let (parts, cur, _, _) := names.foldl (fun (parts, cur, k, at_) f =>
    let cur := cur ++ [f]
    if size (k + 1) - at_ > 1000 then (parts ++ [cur], [], k + 1, size (k + 1)) else (parts, cur, k + 1, at_))
    (([], [], 0, 0) : List (List String) × List String × Nat × Nat)
  if cur.isEmpty then parts else parts ++ [cur]

/-- For `sel`, `Fields.selected fs`, whose fields `Fields.expand fs` are `names`: the literal of the
vocabulary as the constant `n`, and the proof of `sel = n`, where the kernel places the fields of
each stage after the literal of the stage before. `none` where there is one stage. -/
def kernelPlaces (L : IO.Ref Literals) (n : Name) (sel : Expr) (names : List String)
    (step : Name → CommandElabM Unit → CommandElabM Unit) : CommandElabM (Option Expr) := do
  let some (.defnInfo d) := (← getEnv).find? sel.appFn!.constName! | throwError "{n}: no selection of fields"
  -- (`selected fs` is `((expand fs).foldl g a).1`)
  let #[β, γ, fold] := (d.value.beta #[sel.appArg!]).getAppArgs | throwError "{n}: not the first part of a pair"
  let #[ββ, α, g, a, l] := fold.getAppArgs | throwError "{n}: not a fold"
  let foldE (a l : Expr) : Expr := mkAppN fold.getAppFn #[ββ, α, g, a, l]
  let prod (f : Name) (args : Array Expr) : Expr := mkAppN (Lean.mkConst f [Level.zero, Level.zero]) (#[β, γ] ++ args)
  let refl (ty e : Expr) : Expr := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) ty e
  let value (k : Nat) : CommandElabM (Vocab × List (String × Nat × Nat × Nat)) := liftTermElabM <|
    unsafe Meta.evalExpr (Vocab × List (String × Nat × Nat × Nat)) ββ (foldE a (toExpr (names.take k)))
  let values ← (List.range (names.length + 1)).toArray.mapM value
  let stages := placeStages (fun k => values[k]!.1.consts.length) names
  if stages.length ≤ 1 then return none
  step (n ++ `fields) <| kernelRefl (n ++ `fields) (listTy α) l (toExpr names)
  let mut acc := a
  let mut k := 0
  let mut done : Array (Expr × Expr × Expr) := #[]
  for fs in stages do
    k := k + fs.length
    let m := if k == names.length then n else n ++ .mkSimple s!"to{k}"
    let e := foldE acc (toExpr fs)
    let (V, P) := values[k]!
    -- (a first field that builds on no other: its entries as they are, `Fields.selected_one`)
    let alone ← if k == 1 then liftTermElabM <| selectedAlone? (mkApp sel.appFn! (toExpr fs)) else pure none
    kernelFields L m ((alone.map (·.1)).getD (prod ``Prod.fst #[e])) (← share L (toExpr V)) step
    let P := toExpr P
    step (m ++ `places) <| kernelRefl (m ++ `places) γ (prod ``Prod.snd #[e]) P
    let h ← match alone with
      | none => pure (Lean.mkConst (m ++ `eq))
      | some (_, pf) => do
        let one := mkApp l.appFn! (toExpr fs)
        step (m ++ `field) <| kernelRefl (m ++ `field) (listTy α) (toExpr fs) one
        pure <| mkAppN (Lean.mkConst ``foldlFst) #[α, β, γ, g, a, toExpr fs, one, Lean.mkConst m,
          Lean.mkConst (m ++ `field), ← liftTermElabM <| mkEqTrans pf (Lean.mkConst (m ++ `eq))]
    let b := prod ``Prod.mk #[Lean.mkConst m, P]
    done := done.push (toExpr fs, b, mkAppN (Lean.mkConst ``pairEq) #[β, γ, e, Lean.mkConst m, P, h, Lean.mkConst (m ++ `places)])
    acc := b
  -- the stages together, from the last one on
  let some (xs, _, h) := done.back? | throwError "{n}: no stage"
  let mut pf := h
  let mut rest := xs
  for j in [1:done.size] do
    let i := done.size - 1 - j
    let (xs, b, h) := done[i]!
    let all := toExpr (stages.drop i).flatten
    pf := mkAppN (Lean.mkConst ``foldlPart) #[α, ββ, g, if i == 0 then a else done[i - 1]!.2.1, b, acc, all, xs, rest,
      refl (listTy α) all, h, pf]
    rest := all
  let #[_, _, _, P] := acc.getAppArgs | throwError "{n}: no pair"
  let placed := n ++ `placed
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := placed, levelParams := [], type := mkApp3 (Lean.mkConst ``Eq [Level.one]) β sel (Lean.mkConst n)
      value := mkAppN (Lean.mkConst ``foldlFst) #[α, β, γ, g, a, l, toExpr names, Lean.mkConst n, Lean.mkConst (n ++ `fields),
        mkAppN (Lean.mkConst ``fstEq) #[β, γ, foldE a (toExpr names), Lean.mkConst n, P, pf]] }
  return some (Lean.mkConst placed)

/-- For `sel`, `Fields.select fs` with the value `V₀`: its literal as the constant `base`, and
`base.eq : sel = base`. The kernel checks it in the stages of `Vocab.prepare`: what is computed of
the entries is computed from their literal. -/
def kernelSelected (L : IO.Ref Literals) (base : Name) (sel : Expr) (V₀ : Vocab)
    (step : Name → CommandElabM Unit → CommandElabM Unit) : CommandElabM Unit := do
  let selected := mkApp (Lean.mkConst (`Leanify ++ `Fields.selected)) sel.appArg!
  let W₀ : Vocab := { V₀ with needsT := none, index := none, generic := { V₀.generic with info := none, parts := none, phrases := none } }
  let W₁ := W₀.withLookups
  let W₂ := W₁.withInfo
  let n₀ := base ++ `selected; let n₁ := base ++ `lookups; let n₂ := base ++ `info; let n₃ := base ++ `parts
  let app (f : Name) (e : Expr) : Expr := mkApp (Lean.mkConst f) e
  -- (one field alone: what it says itself, and not through the fields before it)
  let alone ← liftTermElabM <| selectedAlone? selected
  -- (a list of a selection of many fields, every field of `math`, has a piece or more for each field,
  -- and the kernel finds the place of a field from all the fields before it: each of some hundred
  -- pieces of a list would cost nearly as much as the whole list)
  let fields ← liftTermElabM <| unsafe Meta.evalExpr (List String) (toTypeExpr (List String))
    (mkApp (Lean.mkConst (`Leanify ++ `Fields.expand)) sel.appArg!)
  let few := fields.length ≤ 8
  L.modify fun l => { l with pieces := few }
  let placed ← if few then kernelPlaces L n₀ selected fields step else pure none
  if placed.isNone then
    kernelFields L n₀ ((alone.map (·.1)).getD selected) (← share L (toExpr W₀)) step
  L.modify fun l => { l with pieces := true }
  kernelFields L n₁ (app ``Vocab.withLookups (Lean.mkConst n₀)) (← share L (toExpr W₁)) step
  kernelFields L n₂ (app ``Vocab.withInfo (Lean.mkConst n₁)) (← share L (toExpr W₂)) step
  kernelFields L n₃ (app ``Vocab.withParts (Lean.mkConst n₂)) (← share L (toExpr V₀)) step
  let some (.defnInfo d) := (← getEnv).find? n₃ | throwError "no literal"
  defineExpr base (Lean.mkConst ``Vocab) d.value
  -- (what an article adds to it is counted by Lean's evaluator, which runs `sel` in its place)
  L.modify fun l => { l with values := l.values.insert base sel }
  let pf ← liftTermElabM do
    let c (f : Name) (h : Expr) : MetaM Expr := mkCongrArg (Lean.mkConst f) h
    let h₀ := Lean.mkConst (n₀ ++ `eq)
    let h₀ ← match placed, alone with
      | some h, _ => pure h
      | none, some (_, h) => mkEqTrans h h₀
      | none, none => pure h₀
    let h₁ ← mkEqTrans (← c ``Vocab.withLookups h₀) (Lean.mkConst (n₁ ++ `eq))
    let h₂ ← mkEqTrans (← c ``Vocab.withInfo h₁) (Lean.mkConst (n₂ ++ `eq))
    mkEqTrans (← c ``Vocab.withParts h₂) (Lean.mkConst (n₃ ++ `eq))
  let ty ← liftTermElabM <| mkEq sel (Lean.mkConst base)
  liftCoreM <| addDecl <| Declaration.thmDecl { name := base ++ `eq, levelParams := [], type := ty, value := pf }

/-- The vocabularies that a module has as literals with their equations (`#leanify_vocabulary`). -/
initialize knownVocabs : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension
    { addEntryFn := Array.push, addImportedFn := fun as => as.flatten }

/-- Make the literal `e` of a vocabulary of a module (`knownVocab?`), with the value `val`, known to
`L`: each of its constants, with the term `run` that Lean's evaluator can run in its place, and
with the literal that it stands for. A vocabulary that an article adds its words to is then
checked against the constants of the module where a field did not change. -/
partial def learnLiteral (L : IO.Ref Literals) (e run val : Expr) : CommandElabM Unit := do
  let env ← getEnv
  match e with
  | .const c _ =>
    if (← L.get).values.contains c then return
    let some (.defnInfo d) := env.find? c | return
    L.modify fun l => { l with values := l.values.insert c run }
    let isStructure := val.isAppOf ``Option.some || val.getAppFn.constName?.any fun m => vocabStructures.contains m.getPrefix
    unless isStructure do
      L.modify fun l => if l.names.contains ⟨val⟩ then l else { l with names := l.names.insert ⟨val⟩ c }
    learnLiteral L d.value run val
  | _ =>
    match e.getAppFn.constName?, e.getAppArgs, val.getAppArgs with
    | some ``Option.some, #[α, a], #[_, v] =>
      if α.constName?.any vocabStructures.contains then
        let dflt ← liftTermElabM <| mkDefault α
        learnLiteral L a (mkApp3 (Lean.mkConst ``Option.getD [Level.zero]) α run dflt) v
    | some ``List.cons, #[α, _, _], _ =>
      -- (a list whose rest is a constant, `kernelPieces`)
      let mut k := 0
      let mut t := e
      while t.isAppOfArity ``List.cons 3 do
        k := k + 1
        t := t.appArg!
      if let .const c _ := t then
        unless (← L.get).values.contains c do
          let rest := mkApp3 (Lean.mkConst ``List.drop [Level.zero]) α (mkRawNatLit k) run
          L.modify fun l => { l with values := l.values.insert c rest }
          if let some (.defnInfo d) := env.find? c then learnLiteral L d.value rest val
    | some m, args, vals =>
      if vocabStructures.contains m.getPrefix then
        for f in getStructureFields env m.getPrefix, a in args, v in vals do
          learnLiteral L a (mkApp (Lean.mkConst (m.getPrefix ++ f)) run) v
    | _, _, _ => return

/-- The constant `N` of the environment with `N.eq : sel = N`, if a module that is imported has
one. The statement of that theorem is what counts, not who registered it. -/
def knownVocab? (sel : Expr) : CommandElabM (Option Name) := do
  let env ← getEnv
  return (knownVocabs.getState env).find? fun n => match env.find? (n ++ `eq) with
    | some (.thmInfo t) => t.type == mkApp3 (Lean.mkConst ``Eq [.one]) (Lean.mkConst ``Vocab) sel (Lean.mkConst n)
    | _ => false

/-- `#leanify_vocabulary N (Fields.select ["types"])` adds the literal of this vocabulary as the
constant `N` and the theorem `N.eq : Fields.select ["types"] = N`, which the kernel checks by
evaluating the vocabulary. An audit that imports the module with it uses the theorem
(`knownVocab?`) and does not evaluate the vocabulary once more for every article. -/
syntax (name := leanifyVocabulary) "#leanify_vocabulary " ident term : command

/-- Right-nested appends `x₀ ++ (x₁ ++ …)`. -/
partial def chainT (xs : List Term) : CommandElabM Term := do
  match xs with
  | [] => `([])
  | [x] => pure x
  | x :: rest => do let r ← chainT rest; `($x ++ $r)

/-- `#leanify_article Foo "article.tex" "fnv1a64:…" with V` compiles the article
with the vocabulary `V` (default `Leanify.Vocab.core`) and records the source and
the compiled document as `Foo.source` and `Foo.doc`. With `set_option leanify.kernel
true` it also proves every stage with Lean's kernel, and then
`Foo.compiled : compileArticle Foo.vocab Foo.source = some Foo.doc`. The pin is
the hash of the article's contents (see `sourcePin`): Lake does not track the
article file, so a changed article must change this Lean file to be recompiled. -/
syntax (name := leanifyArticle) "#leanify_article " ident str str (" with " ident)? : command

register_option leanify.timing : String := {
  defValue := ""
  descr := "append the time taken by each stage of #leanify_article to this file" }

/-- With `leanify.timing` and `diagnostics`: of how many definitions, those that the kernel
unfolded most often in a step, the counts are written. -/
register_option leanify.names : Nat := { defValue := 10, descr := "how many definitions the timing of a step counts" }

/-- Run a stage and report its time when `leanify.timing` is set; with `diagnostics` too, also how
many definitions the kernel unfolded in it, and those that it unfolded most often (memory follows
these numbers). -/
def timed {α : Type} (label : String) (k : CommandElabM α) : CommandElabM α := do
  let file := leanify.timing.get (← getOptions)
  let count := !file.isEmpty && Lean.diagnostics.get (← getOptions)
  if count then modifyEnv Kernel.resetDiag
  let t0 ← IO.monoMsNow
  let a ← k
  if !file.isEmpty then
    let h ← IO.FS.Handle.mk file .append
    h.putStrLn s!"{label}: {(← IO.monoMsNow) - t0} ms"
    if count then
      let cs := (Kernel.getDiagnostics (← getEnv)).unfoldCounter.toArray
      let all := cs.foldl (fun n c => n + c.2) 0
      let most (cs : Array (Name × Nat)) (n : Nat) : String :=
        ", ".intercalate (((cs.qsort fun a b => a.2 > b.2).toList.take n).map fun c => s!"{c.1} {c.2}")
      h.putStrLn s!"  unfolded {all}: {most cs (leanify.names.get (← getOptions))}"
    h.flush
  pure a

@[command_elab leanifyVocabulary] def elabLeanifyVocabulary : CommandElab := fun stx => do
  let n := stx[1].getId
  let (sel, _) ← elabClosed ⟨stx[2]⟩
  unless sel.isAppOfArity (`Leanify ++ `Fields.select) 1 do throwError "expected a vocabulary `Leanify.Fields.select [...]`"
  let V ← liftTermElabM <| unsafe Meta.evalExpr Vocab (Lean.mkConst ``Vocab) sel
  kernelSelected (← IO.mkRef {}) n sel V fun m k => timed s!"vocabulary {m}" k
  modifyEnv (knownVocabs.addEntry · n)

register_option leanify.stages : Nat := {
  defValue := 100
  descr := "debugging: stop #leanify_article after this many stages" }

register_option leanify.sentence : Nat := {
  defValue := 0
  descr := "debugging: of the chunks of sentences, check only the one with this number (from 1), and stop" }

/-- The audit: the kernel evaluates the compiler as well. -/
register_option leanify.kernel : Bool := {
  defValue := false
  descr := "audit: prove every stage of an article's compilation with Lean's kernel (slow)" }

/-- Sentences per kernel-checked chunk of the assembly. -/
register_option leanify.chunk : Nat := {
  defValue := 8
  descr := "number of sentences in each kernel-checked chunk of an article's compilation" }

/-- `#leanify_article`; in the audit, the certificates stage by stage. All proofs are
built as explicit terms: the kernel evaluates the compiler only in the `rfl`
stages (`start`, `preamble`, `paragraphs`, `lex{i}`, `seg{i}`, `segFinished`,
`envsEq`, `run{i}`, `finished`), each on literals. -/
@[command_elab leanifyArticle] def elabLeanifyArticle : CommandElab := fun stx => do
  let ns := stx[1].getId
  let some rel := stx[2].isStrLit? | throwUnsupportedSyntax
  let some pin := stx[3].isStrLit? | throwUnsupportedSyntax
  let vocabName ← match withClause stx[4] with
    | some v => liftCoreM <| realizeGlobalConstNoOverloadWithInfo v
    | none => pure ``Vocab.core
  let V ← liftCoreM <| evalVocab vocabName
  let path ← liftCoreM (resolvePath rel)
  let now := sourcePin (← IO.FS.readFile path)
  unless now == pin do
    throwError "{rel} is pinned as {pin} but its contents are {now}: if the article changed \
      on purpose, update the pin to \"{now}\""
  let src ← readLines path
  -- the notions that the article uses without defining them, from its preamble
  let (declared, unread) := Declared.ofPreamble (src.take ((src.findIdx? isBeginDocument).getD src.length))
  unless unread.isEmpty do
    logWarning m!"{rel}: notions: {String.intercalate ", " (unread.map Codes.toString)} not read: an entry is \
      a noun in words of letters, with its plural in parentheses if it is irregular"
  -- (and the negations `nonX` of adjectives that its text uses)
  let negs := Vocab.nonWords (src.drop ((src.findIdx? isBeginDocument).getD src.length))
  let V := (V.declare declared).negations negs
  -- (and the notions that it defines in sentences that are not read)
  let own := definedTerms V src
  let V := V.declare own
  -- the certificate pins this file alone
  let files ← readSource path
  unless files.inputs.isEmpty do
    logInfo m!"{rel} inputs {String.intercalate ", " files.inputs.toList}: the certificate covers {rel} \
      alone. `leanify flatten` writes one file with all of them."
  let id (n : Name) : Term := mkIdent (ns ++ n)
  let nm (s : String) : Name := Name.mkSimple s
  let c (n : Name) : Expr := Lean.mkConst (ns ++ n)
  let stages := leanify.stages.get (← getOptions)
  defineExpr (ns ++ `sourceHash) (Lean.mkConst ``String) (.lit (.strVal pin))
  -- the vocabulary: the one given, with the notions that the article declares
  -- (compiled as well: the later commands evaluate `Foo.vocab`)
  let compiled (n : Name) (ty val : Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| Declaration.defnDecl
      { name := n, levelParams := [], type := ty, value := val,
        hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }
  if declared.isEmpty && negs.isEmpty && own.isEmpty then
    defineLiteral (ns ++ `declared) declared
    defineExpr (ns ++ `vocab) (Lean.mkConst ``Vocab) (Lean.mkConst vocabName)
  else
    compiled (ns ++ `declared) (toTypeExpr (List Declared)) (toExpr declared)
    compiled (ns ++ `negations) (toTypeExpr (List Codes)) (toExpr negs)
    compiled (ns ++ `defined) (toTypeExpr (List Declared)) (toExpr own)
    compiled (ns ++ `vocab) (Lean.mkConst ``Vocab)
      (mkApp2 (Lean.mkConst ``Vocab.declare)
        (mkApp2 (Lean.mkConst ``Vocab.negations)
          (mkApp2 (Lean.mkConst ``Vocab.declare) (Lean.mkConst vocabName) (Lean.mkConst (ns ++ `declared)))
          (Lean.mkConst (ns ++ `negations)))
        (Lean.mkConst (ns ++ `defined)))
  defineLiteral (ns ++ `source) src
  -- by default, the compiler is run by Lean's evaluator, and that is all
  unless leanify.kernel.get (← getOptions) do
    let some d := compileArticle V src
      | throwError "{rel} could not be read (no \\begin\{document}, or unbalanced math)"
    defineLiteral (ns ++ `doc) d
    defineExpr (ns ++ `kernelChecked) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.false)
    return
  defineExpr (ns ++ `kernelChecked) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let some k := src.findIdx? isBeginDocument | throwError "the article has no \\begin\{document}"
  let some ms := macrosOf (joinLines (src.take k)) | throwError "the preamble macros could not be read"
  let bs := bodyBlocks (src.drop (k + 1)) (linesOffset (src.take (k + 1)))
  defineLiteral (ns ++ `bodyLine) k
  defineLiteral (ns ++ `macros) ms
  -- the blocks, each a constant (its lines)
  let codesTy := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Nat)
  let linesTy := mkApp (Lean.mkConst ``List [Level.zero]) codesTy
  let pairTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (Lean.mkConst ``Nat) linesTy
  for i in [0:bs.length] do
    defineLiteral (ns ++ nm s!"l{i}") bs[i]!.2
  let blockE (i : Nat) : Expr := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) (Lean.mkConst ``Nat)
    linesTy (mkRawNatLit bs[i]!.1) (c (nm s!"l{i}"))
  defineExpr (ns ++ `blocks) (mkApp (Lean.mkConst ``List [Level.zero]) pairTy)
    (listExpr pairTy ((List.range bs.length).map blockE))
  timed "start" do
    kernelEq (ns ++ `start) (← `(List.findIdx? isBeginDocument $(id `source))) (← `(some $(id `bodyLine)))
  timed "preamble" do
    kernelEq (ns ++ `preamble) (← `(macrosOf (joinLines (List.take $(id `bodyLine) $(id `source)))))
      (← `(some $(id `macros)))
  -- (the notions of `Foo.vocab` are those that the preamble of the source declares)
  timed "declared notions" do
    kernelEq (ns ++ `declaredNotions)
      (← `((Declared.ofPreamble (List.take $(id `bodyLine) $(id `source))).1)) (← `($(id `declared)))
  timed "paragraphs" do
    kernelEq (ns ++ `paragraphs)
      (← `(bodyBlocks (List.drop ($(id `bodyLine) + 1) $(id `source))
        (linesOffset (List.take ($(id `bodyLine) + 1) $(id `source)))))
      (← `($(id `blocks)))
  if stages ≤ 3 then return
  -- lexing and segmentation, block by block
  let mut mode : List Bool := []
  let mut seg : Segment.St := {}
  let segTy := Lean.mkConst ``Segment.St
  defineLiteral (ns ++ nm "mode0") mode
  defineExpr (ns ++ nm "seg0") segTy (toExpr seg)
  let mut sss : Array (List Sentence) := #[]
  for i in [0:bs.length] do
    let text := joinLines bs[i]!.2
    defineLiteral (ns ++ nm s!"b{i}") text
    timed s!"joining block {i}" do
      kernelEq (ns ++ nm s!"join{i}") (← `(joinLines $(id (nm s!"l{i}")))) (← `($(id (nm s!"b{i}"))))
    let some (t, m') := lexBlock ms text mode | throwError "block {i} could not be lexed"
    defineLiteral (ns ++ nm s!"t{i}") t
    defineLiteral (ns ++ nm s!"mode{i+1}") m'
    timed s!"lexing block {i}" do
      kernelEq (ns ++ nm s!"lex{i}")
        (← `(lexBlock $(id `macros) $(id (nm s!"b{i}")) $(id (nm s!"mode{i}"))))
        (← `(some ($(id (nm s!"t{i}")), $(id (nm s!"mode{i+1}")))))
    let (ss, seg') := segBlock bs[i]!.1 (t ++ blockBreak m') seg
    defineLiteral (ns ++ nm s!"ss{i}") ss
    defineExpr (ns ++ nm s!"seg{i+1}") segTy (toExpr seg')
    timed s!"segmenting block {i}" do
      kernelEq (ns ++ nm s!"seg{i}Eq")
        (← `(segBlock $(quote bs[i]!.1) ($(id (nm s!"t{i}")) ++ blockBreak $(id (nm s!"mode{i+1}")))
          $(id (nm s!"seg{i}"))))
        (← `(($(id (nm s!"ss{i}")), $(id (nm s!"seg{i+1}")))))
    sss := sss.push ss
    mode := m'
    seg := seg'
  let n := bs.length
  -- the chain of blocks, from the last one
  let appendFn ← liftTermElabM do
    let e ← Term.elabTerm (← `(fun (a b : List Sentence) => a ++ b)) none
    Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let sentTy := Lean.mkConst ``Sentence
  timed "lexing composition" do
    let mut tail : Expr := mkApp (Lean.mkConst ``List.nil [Level.zero]) pairTy
    let mut rest : Expr := mkApp (Lean.mkConst ``List.nil [Level.zero]) sentTy
    let mut chain : Expr := mkApp3 (Lean.mkConst ``lexSeg_nil) (c `macros) (c (nm s!"mode{n}")) (c (nm s!"seg{n}"))
    for j in [0:n] do
      let i := n - 1 - j
      chain := mkAppN (Lean.mkConst ``lexSeg_cons) #[c `macros, mkRawNatLit bs[i]!.1, c (nm s!"l{i}"),
        c (nm s!"b{i}"), tail, c (nm s!"mode{i}"), c (nm s!"mode{i+1}"), c (nm s!"mode{n}"), c (nm s!"seg{i}"),
        c (nm s!"seg{i+1}"), c (nm s!"seg{n}"), c (nm s!"t{i}"), c (nm s!"ss{i}"), rest,
        c (nm s!"join{i}"), c (nm s!"lex{i}"), c (nm s!"seg{i}Eq"), chain]
      tail := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) pairTy (blockE i) tail
      rest := (mkApp2 appendFn (c (nm s!"ss{i}")) rest).headBeta
    defineExpr (ns ++ `sentencesRaw) (mkApp (Lean.mkConst ``List [Level.zero]) sentTy) rest
    let stTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero])
      (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Bool)) segTy
    let resTy := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) (mkApp (Lean.mkConst ``List [Level.zero]) sentTy) stTy
    let lhs := mkApp4 (Lean.mkConst ``lexSeg) (c `macros) (c `blocks) (c `mode0) (c `seg0)
    let rhs := mkApp2 (Lean.mkConst ``Option.some [Level.zero]) resTy
      (mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) (mkApp (Lean.mkConst ``List [Level.zero]) sentTy) stTy
        (c `sentencesRaw) (mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero])
          (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Bool)) segTy (c (nm s!"mode{n}")) (c (nm s!"seg{n}"))))
    let ty ← liftTermElabM <| mkEq lhs rhs
    liftCoreM <| addDecl <| Declaration.thmDecl { name := ns ++ `lexSegmented, levelParams := [], type := ty, value := chain }
  let ss := Standing.expand (sss.toList.flatten ++ segFinish seg)
  defineLiteral (ns ++ `sentences) ss
  timed "segmentation end" do
    kernelEq (ns ++ `segFinished) (← `(Standing.expand ($(id `sentencesRaw) ++ segFinish $(id (nm s!"seg{n}")))))
      (← `($(id `sentences)))
  if stages ≤ 5 then return
  -- assembly, in chunks of sentences
  let size := max 1 (leanify.chunk.get (← getOptions))
  let m := max 1 ((ss.length + size - 1) / size)
  -- the vocabulary as a literal, which the kernel checks once (`Foo.vocabEq`): the steps
  -- read it, and do not evaluate the vocabulary again (`Fields.select`, the lists of the
  -- constants), since the kernel keeps nothing from one step to the next
  let L ← IO.mkRef ({} : Literals)
  let value : Name := ns ++ `vocabValue
  let step (n : Name) (k : CommandElabM Unit) : CommandElabM Unit :=
    timed s!"vocabulary {n.replacePrefix ns .anonymous}" k
  let selected : Option Expr := match (← getEnv).find? vocabName with
    | some (.defnInfo d) => if d.value.isAppOfArity (`Leanify ++ `Fields.select) 1 then some d.value else none
    | _ => none
  -- (the literal and its equation from a module that is imported, `#leanify_vocabulary`)
  let known ← match selected with
    | some sel => knownVocab? sel
    | none => pure none
  let base : Name := known.getD (ns ++ `vocabBase)
  if known.isNone then
    let V₀ ← liftCoreM <| evalVocab vocabName
    match selected with
    | some sel => kernelSelected L base sel V₀ step
    | none => kernelFields L base (Lean.mkConst vocabName) (← share L (toExpr V₀)) step
  let baseEq ← liftTermElabM <| mkEq (Lean.mkConst vocabName) (Lean.mkConst base)
  -- (the notions that the article declares, after it)
  let ofArticle : Option Expr := if declared.isEmpty && negs.isEmpty && own.isEmpty then none else
    some (.lam `v (Lean.mkConst ``Vocab) (mkApp2 (Lean.mkConst ``Vocab.declare)
        (mkApp2 (Lean.mkConst ``Vocab.negations)
          (mkApp2 (Lean.mkConst ``Vocab.declare) (.bvar 0) (Lean.mkConst (ns ++ `declared)))
          (Lean.mkConst (ns ++ `negations)))
        (Lean.mkConst (ns ++ `defined))) .default)
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := ns ++ `vocabBaseEq, levelParams := [], type := baseEq, value := Lean.mkConst (base ++ `eq) }
  let pf ← match ofArticle with
    | none =>
      -- (the literal itself, with its fields: `defineNext` reads them)
      let some (.defnInfo d) := (← getEnv).find? base | throwError "no literal"
      defineExpr value (Lean.mkConst ``Vocab) d.value
      pure (Lean.mkConst (ns ++ `vocabBaseEq))
    | some f =>
      if let some sel := known.bind fun _ => selected then
        learnLiteral L (Lean.mkConst base) sel (← share L (toExpr (← liftCoreM <| evalVocab vocabName)))
      -- The vocabulary with article-local notions is an application to the
      -- checked base. For small vocabularies, use the direct kernel equality
      -- instead of compiling projections from this application into list pieces.
      -- The latter can produce invalid temporary IR in Lean's evaluator.
      let split := (← L.get).pieces
      if V.consts.length ≤ 1000 then L.modify fun l => { l with pieces := false }
      kernelFields L value (f.beta #[Lean.mkConst base]) (← share L (toExpr V)) step
      L.modify fun l => { l with pieces := split }
      liftTermElabM do mkEqTrans (← mkCongrArg f (Lean.mkConst (ns ++ `vocabBaseEq))) (Lean.mkConst (value ++ `eq))
  let eqName := ns ++ `vocabEq
  let ty ← liftTermElabM <| mkEq (Lean.mkConst (ns ++ `vocab)) (Lean.mkConst value)
  liftCoreM <| addDecl <| Declaration.thmDecl { name := eqName, levelParams := [], type := ty, value := pf }
  let vocabE := Lean.mkConst (ns ++ `vocabValue)
  let envs := envTable V ss
  defineLiteral (ns ++ `envs) envs
  kernelEq (ns ++ `envsEq) (← `(envTable $(id `vocabValue) $(id `sentences))) (← `($(id `envs)))
  let cstateTy := Lean.mkConst ``CState
  let mut cs : CState := { st := { vocab := V } }
  defineExpr (ns ++ nm "cstate0") cstateTy (cstateExpr vocabE cs)
  -- (the vocabulary of the states: the article's, and once sentences have bound types or read
  -- maps between them, a constant with the entries read at them after the others, `defineNext`)
  let mut vocabNow : Name := value
  let only := leanify.sentence.get (← getOptions)
  for i in [0:m] do
    let part := (ss.drop (i * size)).take size
    defineLiteral (ns ++ nm s!"sents{i}") part
    let before := cs.st.vocab
    cs := compileAll envs cs part
    let added := before.entriesAfter cs.st.vocab
    if added != ({} : Vocab) then
      defineNext L (ns ++ nm s!"vocab{i+1}") vocabNow cs.st.vocab added
      vocabNow := ns ++ nm s!"vocab{i+1}"
    defineExpr (ns ++ nm s!"cstate{i+1}") cstateTy (← share L (cstateExpr (Lean.mkConst vocabNow) cs))
    unless only == 0 || only == i + 1 do continue
    timed s!"sentences chunk {i}" do
      kernelEq (ns ++ nm s!"run{i}")
        (← `(compileAll $(id `envs) $(id (nm s!"cstate{i}")) $(id (nm s!"sents{i}"))))
        (← `($(id (nm s!"cstate{i+1}"))))
  unless only == 0 do return
  let sentParts := (List.range m).map fun i => id (nm s!"sents{i}")
  kernelEq (ns ++ `sentsSplit) (← `($(id `sentences))) (← chainT sentParts)
  -- the composition of the chunks, as an explicit proof term (no unification on literals)
  timed "assembly composition" do
    let tails ← (List.range m).mapM fun j => do
      let (e, _) ← elabClosed (← chainT (sentParts.drop j))
      pure e
    let envsE := Lean.mkConst (ns ++ `envs)
    let cE (j : Nat) : Expr := Lean.mkConst (ns ++ nm s!"cstate{j}")
    let sE (j : Nat) : Expr := Lean.mkConst (ns ++ nm s!"sents{j}")
    let runE (j : Nat) : Expr := Lean.mkConst (ns ++ nm s!"run{j}")
    let compileAllE (c r : Expr) : Expr := mkApp3 (Lean.mkConst ``compileAll) envsE c r
    let mut chain := runE (m - 1)
    for k in [0:m - 1] do
      let j := m - 2 - k
      let r := tails[j + 1]!
      let step1 := mkApp4 (Lean.mkConst ``compileAll_append) envsE (cE j) (sE j) r
      let f ← liftTermElabM do
        withLocalDeclD `c (Lean.mkConst ``CState) fun c => mkLambdaFVars #[c] (compileAllE c r)
      let step2 ← liftTermElabM <| mkCongrArg f (runE j)
      chain ← liftTermElabM <| do mkEqTrans step1 (← mkEqTrans step2 chain)
    let ty ← liftTermElabM <| mkEq (compileAllE (cE 0) tails[0]!) (cE m)
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := ns ++ `ranChain, levelParams := [], type := ty, value := chain }
    let split ← liftTermElabM <|
      mkCongrArg (mkApp2 (Lean.mkConst ``compileAll) envsE (cE 0)) (Lean.mkConst (ns ++ `sentsSplit))
    let pf ← liftTermElabM <| mkEqTrans split (Lean.mkConst (ns ++ `ranChain))
    let ty ← liftTermElabM <| mkEq (compileAllE (cE 0) (Lean.mkConst (ns ++ `sentences))) (cE m)
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := ns ++ `ranAll, levelParams := [], type := ty, value := pf }
  let d := finish ss cs
  defineLiteral (ns ++ `doc) d
  timed "closing" do
    kernelEq (ns ++ `finished) (← `(finish $(id `sentences) $(id (nm s!"cstate{m}")))) (← `($(id `doc)))
  let thm ← `(command| theorem $(mkIdent (ns ++ `assembled)) :
      assemble $(id `vocab) $(id `sentences) = $(id `doc) := by
        unfold assemble; rw [$(id `vocabEq):term, $(id `envsEq):term]
        exact (congrArg (finish $(id `sentences)) $(id `ranAll)).trans $(id `finished))
  elabCommand thm
  let fin ← `(command| theorem $(mkIdent (ns ++ `compiled)) :
      compileArticle $(id `vocab) $(id `source) = some $(id `doc) :=
    compileArticle_eq $(id `start) $(id `preamble) $(id `paragraphs) $(id `lexSegmented)
      $(id `segFinished) $(id `assembled))
  elabCommand fin

/-- Obsolete: a lexing certificate of an earlier version, which cached a part of the
kernel's work. It does nothing now, so that old cache modules still build; `leanify
prepare` removes their import, and the files can be deleted. -/
syntax (name := leanifyLexCache) "#leanify_lex_cache " str str str : command

@[command_elab leanifyLexCache] def elabLeanifyLexCache : CommandElab := fun _ => pure ()

/-- `#leanify_check "article.tex" with V` compiles the article natively and
reports the sentences without a reading, as warnings. It certifies nothing; it
is the fast loop while writing. -/
syntax (name := leanifyCheck) "#leanify_check " str (" with " ident)? : command

@[command_elab leanifyCheck] def elabLeanifyCheck : CommandElab := fun stx => do
  let some rel := stx[1].isStrLit? | throwUnsupportedSyntax
  let vocabName ← match withClause stx[2] with
    | some v => liftCoreM <| realizeGlobalConstNoOverloadWithInfo v
    | none => pure ``Vocab.core
  let V ← liftCoreM <| evalVocab vocabName
  let path ← liftCoreM (resolvePath rel)
  let lines ← readLines path
  match readArticle V lines with
  | none => throwError "{rel} could not be read (no \\begin\{document}, or unbalanced math)"
  | some { vocab := V, doc := d, .. } =>
    let (out, cov) := diagnostics V rel lines d true false
    for l in out do logWarning l
    logInfo m!"{d.globs.length} definitions, {d.claims.length} claims\n{cov.render}"

end Leanify
