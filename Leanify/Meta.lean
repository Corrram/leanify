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
again in every chunk. It is checked field by field and long lists in parts (`kernelFields`,
`kernelList`), and a vocabulary of fields in the stages of `Vocab.prepare`, each from the literal
of the stage before. -/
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
  let stE := toExpr { c.st with vocab := {} }
  let stE := match stE.getAppFn, stE.getAppArgs with
    | f, args => if h : 0 < args.size then mkAppN f (args.set 0 vocab) else stE
  mkApp4 (Lean.mkConst ``CState.mk) stE (toExpr c.idx) (toExpr c.outcomesRev) (toExpr c.proofs)

def defineExpr (n : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val,
      hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }

/-- The literals of an audit: each subterm once in memory (`shareCommon`; the vocabulary has ten
times as many without it, and the kernel compares two of them by their address), and the constants
that stand for the literals of lists and structures so far. -/
structure Literals where
  shared : ShareCommon.State ShareCommon.objectFactory := default
  names : Std.HashMap ExprStructEq Name := {}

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
  [``Vocab, ``Generic, ``GenericInfo, ``GenericParts, ``GenericPart, ``VocabIndex]

attribute [ext] GenericInfo GenericPart GenericParts Generic VocabIndex Vocab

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

/-- The literal `val` as the constant `n`, and `n.eq : lhs = n`, which the kernel checks by
evaluating `lhs`. Where `val` is a structure of `vocabStructures` (or `some` of one), each of its
fields is a constant of its own and its equation a step of its own, and a long list is checked in
parts (`kernelList`): the kernel keeps nothing from one step to the next, so its memory is that of
the costliest step and not of them all. -/
partial def kernelFields (L : IO.Ref Literals) (n : Name) (lhs val : Expr)
    (step : Name → CommandElabM Unit → CommandElabM Unit) : CommandElabM Unit := do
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
      if xs.length > 1000 then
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

/-- The literal of the vocabulary of a compiler state as the constant `n`: the one of the state
before, `m`, with the fields that have more entries now (`added`, `Vocab.entriesAfter`) written
again. A step then reads every vocabulary as it stands, and does not put together again what the
steps before it have added. -/
def defineNext (L : IO.Ref Literals) (n m : Name) (V added : Vocab) : CommandElabM Unit := do
  let fields := getStructureFields (← getEnv) ``Vocab
  let changed : List (Name × Expr) :=
    (if added.adjectives.isEmpty then [] else [(`adjectives, toExpr V.adjectives)]) ++
    (if added.nouns.isEmpty then [] else [(`nouns, toExpr V.nouns)]) ++
    (if added.mods.isEmpty then [] else [(`mods, toExpr V.mods)]) ++
    (if added.notions.isEmpty then [] else [(`notions, toExpr V.notions)]) ++
    (if added.methods.isEmpty then [] else [(`methods, toExpr V.methods)]) ++
    (if added.methodTys.isEmpty then [] else [(`methodTys, toExpr V.methodTys)]) ++
    (if added.symbols.isEmpty then [] else [(`symbols, toExpr V.symbols)]) ++
    (if added.globNeeds.isEmpty then [] else [(`globNeeds, toExpr V.globNeeds)]) ++
    (if added.tyClasses.isEmpty then [] else [(`tyClasses, toExpr V.tyClasses)]) ++
    (if added.generic == {} then [] else [(`generic, toExpr V.generic)])
  for (f, e) in changed do defineFields L (n ++ f) (← share L e)
  let some (.defnInfo d) := (← getEnv).find? m | throwError "{m} is not defined"
  let args := d.value.getAppArgs
  defineExpr n (Lean.mkConst ``Vocab) (mkAppN d.value.getAppFn (fields.zipIdx.map fun (f, i) =>
    if changed.any (·.1 == f) then Lean.mkConst (n ++ f) else args[i]!))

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

/-- Run a stage and report its time when `leanify.timing` is set. -/
def timed {α : Type} (label : String) (k : CommandElabM α) : CommandElabM α := do
  let t0 ← IO.monoMsNow
  let a ← k
  let file := leanify.timing.get (← getOptions)
  if !file.isEmpty then
    let h ← IO.FS.Handle.mk file .append
    h.putStrLn s!"{label}: {(← IO.monoMsNow) - t0} ms"
    h.flush
  pure a

register_option leanify.stages : Nat := {
  defValue := 100
  descr := "debugging: stop #leanify_article after this many stages" }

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
  let envs := envTable ss
  defineLiteral (ns ++ `envs) envs
  kernelEq (ns ++ `envsEq) (← `(envTable $(id `sentences))) (← `($(id `envs)))
  let size := max 1 (leanify.chunk.get (← getOptions))
  let m := max 1 ((ss.length + size - 1) / size)
  -- the vocabulary as a literal, which the kernel checks once (`Foo.vocabEq`): the steps
  -- read it, and do not evaluate the vocabulary again (`Fields.select`, the lists of the
  -- constants), since the kernel keeps nothing from one step to the next
  let L ← IO.mkRef ({} : Literals)
  let value : Name := ns ++ `vocabValue
  let step (n : Name) (k : CommandElabM Unit) : CommandElabM Unit :=
    timed s!"vocabulary {n.replacePrefix ns .anonymous}" k
  -- (a vocabulary of fields, `Fields.select`, in the stages of `Vocab.prepare`: what is computed
  -- of the entries is computed from their literal)
  let selected : Option Expr := match (← getEnv).find? vocabName with
    | some (.defnInfo d) =>
      if d.value.isAppOfArity (`Leanify ++ `Fields.select) 1 then
        some (mkApp (Lean.mkConst (`Leanify ++ `Fields.selected)) d.value.appArg!) else none
    | _ => none
  let V₀ ← liftCoreM <| evalVocab vocabName
  let base : Name := ns ++ `vocabBase
  match selected with
  | some sel =>
    let W₀ : Vocab := { V₀ with needsT := none, index := none, generic := { V₀.generic with info := none, parts := none } }
    let W₁ := W₀.withLookups
    let W₂ := W₁.withInfo
    let n₀ := base ++ `selected; let n₁ := base ++ `lookups; let n₂ := base ++ `info; let n₃ := base ++ `parts
    let app (f : Name) (e : Expr) : Expr := mkApp (Lean.mkConst f) e
    kernelFields L n₀ sel (← share L (toExpr W₀)) step
    kernelFields L n₁ (app ``Vocab.withLookups (Lean.mkConst n₀)) (← share L (toExpr W₁)) step
    kernelFields L n₂ (app ``Vocab.withInfo (Lean.mkConst n₁)) (← share L (toExpr W₂)) step
    kernelFields L n₃ (app ``Vocab.withParts (Lean.mkConst n₂)) (← share L (toExpr V₀)) step
    defineExpr base (Lean.mkConst ``Vocab) (Lean.mkConst n₃)
    let pf ← liftTermElabM do
      let c (f : Name) (h : Expr) : MetaM Expr := mkCongrArg (Lean.mkConst f) h
      let h₁ ← mkEqTrans (← c ``Vocab.withLookups (Lean.mkConst (n₀ ++ `eq))) (Lean.mkConst (n₁ ++ `eq))
      let h₂ ← mkEqTrans (← c ``Vocab.withInfo h₁) (Lean.mkConst (n₂ ++ `eq))
      mkEqTrans (← c ``Vocab.withParts h₂) (Lean.mkConst (n₃ ++ `eq))
    let ty ← liftTermElabM <| mkEq (Lean.mkConst vocabName) (Lean.mkConst base)
    liftCoreM <| addDecl <| Declaration.thmDecl { name := base ++ `eq, levelParams := [], type := ty, value := pf }
  | none => kernelFields L base (Lean.mkConst vocabName) (← share L (toExpr V₀)) step
  -- (the notions that the article declares, after it)
  let ofArticle : Option Expr := if declared.isEmpty && negs.isEmpty && own.isEmpty then none else
    some (.lam `v (Lean.mkConst ``Vocab) (mkApp2 (Lean.mkConst ``Vocab.declare)
        (mkApp2 (Lean.mkConst ``Vocab.negations)
          (mkApp2 (Lean.mkConst ``Vocab.declare) (.bvar 0) (Lean.mkConst (ns ++ `declared)))
          (Lean.mkConst (ns ++ `negations)))
        (Lean.mkConst (ns ++ `defined))) .default)
  let pf ← match ofArticle with
    | none =>
      -- (the literal itself, with its fields: `defineNext` reads them)
      let some (.defnInfo d) := (← getEnv).find? (if selected.isSome then base ++ `parts else base) | throwError "no literal"
      defineExpr value (Lean.mkConst ``Vocab) d.value
      pure (Lean.mkConst (base ++ `eq))
    | some f =>
      kernelFields L value (f.beta #[Lean.mkConst base]) (← share L (toExpr V)) step
      liftTermElabM do mkEqTrans (← mkCongrArg f (Lean.mkConst (base ++ `eq))) (Lean.mkConst (value ++ `eq))
  let eqName := ns ++ `vocabEq
  let ty ← liftTermElabM <| mkEq (Lean.mkConst (ns ++ `vocab)) (Lean.mkConst value)
  liftCoreM <| addDecl <| Declaration.thmDecl { name := eqName, levelParams := [], type := ty, value := pf }
  let vocabE := Lean.mkConst (ns ++ `vocabValue)
  let cstateTy := Lean.mkConst ``CState
  let mut cs : CState := { st := { vocab := V } }
  defineExpr (ns ++ nm "cstate0") cstateTy (cstateExpr vocabE cs)
  -- (the vocabulary of the states: the article's, and once sentences have bound types or read
  -- maps between them, a constant with the entries read at them after the others, `defineNext`)
  let mut vocabNow : Name := value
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
    timed s!"sentences chunk {i}" do
      kernelEq (ns ++ nm s!"run{i}")
        (← `(compileAll $(id `envs) $(id (nm s!"cstate{i}")) $(id (nm s!"sents{i}"))))
        (← `($(id (nm s!"cstate{i+1}"))))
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
        unfold assemble; rw [$(id `envsEq):term, $(id `vocabEq):term]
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
  let V := V.forArticleRead lines
  match compileArticle V lines with
  | none => throwError "{rel} could not be read (no \\begin\{document}, or unbalanced math)"
  | some d =>
    let (out, cov) := diagnostics V rel lines d true false
    for l in out do logWarning l
    logInfo m!"{d.globs.length} definitions, {d.claims.length} claims\n{cov.render}"

end Leanify
