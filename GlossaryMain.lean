import Leanify.Library.Fields
import Leanify.Render

/-! `lake exe glossary > docs/glossary.md` writes the glossary of the vocabulary:
every phrase of every field, with its type and meaning. -/

open Leanify hiding phraseText

def mtokText : MTok → String
  | .id n => Codes.toString n
  | .digit d => toString d
  | .sym c => String.singleton (Char.ofNat c)
  | .cmd n => "\\" ++ Codes.toString n ++ " "
  | .lb => "{" | .rb => "}"
  | .setl => "\\{" | .setr => "\\}"
  | .row => "\\\\" | .diff => "d"
  | .text w => "\\text{" ++ Codes.toString w ++ "}"
  | .begin e => "\\begin{" ++ Codes.toString e ++ "}"
  | .finish e => "\\end{" ++ Codes.toString e ++ "}"

def toksText (ts : List MTok) : String := (String.join (ts.map mtokText)).trimAsciiEnd.toString

/-- A phrase as written (`$x$` for the variable, `$a$`, `$b$`, … for arguments). -/
def phraseText (p : Phrase) (start : Nat := 0) : String := Id.run do
  let names := ["x", "a", "b", "c", "d", "e"]
  let mut k := start
  let mut out : List String := []
  for it in p do
    match it with
    | .w w => out := out ++ [Codes.toString w]
    | .m ts => out := out ++ ["$" ++ toksText ts ++ "$"]
    | .v => out := out ++ ["$" ++ names.getD k "y" ++ "$"]; k := k + 1
    | .f segs =>
      let mut s := ""
      let mut first := true
      for seg in segs do
        if !first then s := s ++ names.getD k "y"; k := k + 1
        s := s ++ toksText seg
        first := false
      out := out ++ ["$" ++ s ++ "$"]
  return (" ".intercalate out).replace " - " "-" |>.replace " , " ", " |>.replace " / " "/"

/-- A type, with the names of the field's own types (`B0` without one) and classes. -/
def tyTextC (ts : List Codes) (cs : List Codes) : Ty → String
  | .real => "ℝ" | .prop => "Prop"
  | .base k => match ts[k]? with
    | some n => "$" ++ Codes.toString n ++ "$"
    | none => s!"B{k}"
  | .fn a b => (match a with | .fn .. => "(" ++ tyTextC ts cs a ++ ")" | _ => tyTextC ts cs a) ++ " → " ++ tyTextC ts cs b
  -- (an entry written for every type: `α` is the type that a sentence binds)
  | .par j => ["α", "β", "γ"].getD j s!"α{j}"
  | .kind _ => "a type"
  | .tvar n => s!"T{n}"
  | .tcon c => match cs[c]? with
    | some n => Codes.toString n
    | none => s!"C{c}"
  | .tapp f a => tyTextC ts cs f ++ " " ++ tyTextC ts cs a

/-- A type, with the names of the field's own types. -/
def tyText (ts : List Codes) (t : Ty) : String := tyTextC ts [] t

/-- A piece of notation on a type (`$+$`). -/
def opText : OpKey → String
  | .ofReal => "a real number" | .add => "$+$" | .sub => "$-$" | .mul => "$\\cdot$" | .div => "$/$"
  | .neg => "$-$ (sign)" | .pow => "$x^n$" | .abs => "$\\lvert x\\rvert$" | .sum => "$\\sum_{k=a}^{b}$"
  | .prod => "$\\prod_{k=a}^{b}$" | .le => "$\\le$" | .lt => "$<$"
  | .fn n => (if n.head? == some 92 then "$" ++ Codes.toString n ++ "$" else "$\\operatorname{" ++ Codes.toString n ++ "}$")
  | .decor n => if n.head? == some 94 then "$x" ++ Codes.toString n ++ "$" else "$" ++ Codes.toString n ++ "{x}$"
  | .call => "$x(t)$"
  | .eq => "$=$" | .ofRealIn => "a number in a set" | .inv => "$x^{-1}$" | .sig => "$f\\colon A\\to B$"

def cell (s : String) : String := s.replace "|" "\\|"

def fieldSection (name : String) (V : Vocab) : List String :=
  [s!"## `{name}`", ""] ++
  (if V.nouns.isEmpty then [] else
    ["| Noun | Of | Meaning |", "| --- | --- | --- |"] ++
    V.nouns.map (fun n => s!"| {cell (phraseText n.sing)} | {tyText V.types n.ty} | {cell n.doc} |") ++ [""]) ++
  (if V.mods.isEmpty then [] else
    ["| Adjective or phrase | Of | Meaning |", "| --- | --- | --- |"] ++
    V.mods.map (fun m => s!"| {cell (phraseText m.phrase)} | {tyText V.types m.ty} | {cell m.doc} |") ++ [""]) ++
  (if V.adjectives.isEmpty then [] else
    ["| Adjective | Of | Meaning |", "| --- | --- | --- |"] ++
    V.adjectives.map (fun a =>
      let words := " ".intercalate (a.words.map Codes.toString) ++ (if a.onDomain then " [on $A$]" else "")
      s!"| {cell words} | {tyText V.types a.ty} | {cell a.doc} |") ++ [""]) ++
  (if V.notions.isEmpty then [] else
    ["| Notion | Type | Meaning |", "| --- | --- | --- |"] ++
    V.notions.map (fun n => s!"| {cell (phraseText n.name 1)} | {tyText V.types n.ty} | {cell n.doc} |") ++ [""]) ++
  (if V.symbols.isEmpty then [] else
    ["| Symbol | Type | Meaning |", "| --- | --- | --- |"] ++
    V.symbols.map (fun s => s!"| ${cell (Codes.toString s.sym)}$ | {tyText V.types s.ty} | {cell s.doc} |") ++ [""]) ++
  (if V.methods.isEmpty then [] else
    ["| Notation | On | Meaning |", "| --- | --- | --- |"] ++
    V.methods.map (fun m => s!"| {cell (opText m.op)} | {tyText V.types m.ty} | {cell m.doc} |") ++ [""]) ++
  -- the entries written for every type: read at each type that a sentence binds
  (let G := V.generic
   let cs := V.tycons.map (·.lean)
   let ty := tyTextC V.types cs
   (if G.kinds.isEmpty then [] else
    ["A sentence binds a type by one of these nouns (`Let $G$ be a group`), with the adjectives after them:", "",
     "| Noun of types | Meaning |", "| --- | --- |"] ++
    (G.kinds.filter fun (n : Noun) => !(phraseText n.sing).contains '@').map (fun n => s!"| {cell (phraseText n.sing)} | {cell n.doc} |") ++ [""] ++
    ["| Adjective of such a noun | Meaning |", "| --- | --- |"] ++
    (G.kindMods.filter fun (m : Modifier) => !(phraseText m.phrase).contains '@').map (fun m => s!"| {cell (phraseText m.phrase)} | {cell m.doc} |") ++ [""] ++
    -- the words that only the reading writes (a word with `@` is never a word of an article)
    (let ks := G.kinds.filter fun (n : Noun) => (phraseText n.sing).contains '@'
     let ms := G.kindMods.filter fun (m : Modifier) => (phraseText m.phrase).contains '@'
     if ks.isEmpty && ms.isEmpty then [] else
      ["The reading binds a type by itself with the words below (no article can write a word with `@`):", "",
       "| Written by the reading | Meaning |", "| --- | --- |"] ++
      ks.map (fun n => s!"| {cell (phraseText n.sing)} | {cell n.doc} |") ++
      ms.map (fun m => s!"| {cell (phraseText m.phrase)} | {cell m.doc} |") ++ [""]) ++
    -- the constants with which the reading builds a type from types, by their roles
    (let roles := V.constIncl.zipIdx.filter fun ((r, _) : Codes × Nat) => !r.isEmpty
     if roles.isEmpty then [] else
      ["The reading builds a type from types with the constants below, each by its role: a set of",
       "objects as a domain has its `inclusion`; the product `$X\\times Y$` of two types, bound where a",
       "formula writes it, has its `first` and `second` projection and its `pair`, and `product` says",
       "that the three make it the product. A theorem of the last column gives Lean's type for it.", "",
       "| Role | Lean meaning | Theorem |", "| --- | --- | --- |"] ++
      roles.map (fun ((r, i) : Codes × Nat) =>
        let thms := (((V.constBuilt[i]?).getD []).splitOn 32).filter (!·.isEmpty)
        s!"| {Codes.toString r} | `{Codes.toString ((V.constLean[i]?).getD [])}` | {", ".intercalate (thms.map fun t => "`" ++ Codes.toString t ++ "`")} |") ++ [""])) ++
   (if G.nouns.isEmpty then [] else
    ["The words below are read at every such type `α` whose classes have what they need; those about",
     "maps `α → β`, between two such types (or from one into the numbers):", "",
     "| Noun | Of | Meaning |", "| --- | --- | --- |"] ++
    G.nouns.map (fun n => s!"| {cell (phraseText n.sing)} | {ty n.ty} | {cell n.doc} |") ++ [""]) ++
   (if G.mods.isEmpty then [] else
    ["| Adjective or phrase | Of | Meaning |", "| --- | --- | --- |"] ++
    G.mods.map (fun m => s!"| {cell (phraseText m.phrase)} | {ty m.ty} | {cell m.doc} |") ++ [""]) ++
   (if G.notions.isEmpty then [] else
    ["| Notion | Type | Meaning |", "| --- | --- | --- |"] ++
    G.notions.map (fun n => s!"| {cell (phraseText n.name 1)} | {ty n.ty} | {cell n.doc} |") ++ [""]) ++
   (if G.methods.isEmpty then [] else
    ["| Notation | On | Meaning |", "| --- | --- | --- |"] ++
    G.methods.map (fun m => s!"| {cell (opText m.op)} | {ty m.ty} | {cell m.doc} |") ++ [""]) ++
   (if V.tycons.isEmpty then [] else
    ["| Class | Lean | Gives | Numerals |", "| --- | --- | --- | --- |"] ++
    V.tycons.map (fun c =>
      let gives := ", ".intercalate (c.gives.map fun g => ((V.tycons[g]?).map fun x => "`" ++ Codes.toString x.lean ++ "`").getD "")
      let nums := ", ".intercalate (c.numerals.map fun n => if n ≥ 2 then "`2`, `3`, …" else s!"`{n}`")
      s!"| {cell (Codes.toString c.name)} | `{Codes.toString c.lean}` | {gives} | {nums} |") ++ [""]) ++
   (if V.tyClasses.isEmpty then [] else
    ["The other types with such classes, as the codomain of a map of a type that a sentence binds:", ""] ++
    V.tyClasses.map (fun (t, tcs) =>
      "* " ++ tyText V.types t ++ ": " ++ ", ".intercalate (tcs.filterMap fun c => match c.conApp with
        | some (k, _) => (V.tycons[k]?).map fun x => "`" ++ Codes.toString x.lean ++ "`"
        | none => none)) ++ [""]))

/-- The tree of the bundles, from `math` down, as nested list items. -/
partial def bundleTree (b : String) (depth : Nat) : List String :=
  let pad := String.ofList (List.replicate (2 * depth) ' ')
  match Fields.bundles.lookup b with
  | some ms => s!"{pad}* `{b}`" :: ms.flatMap fun m => bundleTree m (depth + 1)
  | none => [s!"{pad}* `{b}`"]

/-- The bundles: the tree, and each with its fields. -/
def bundleSection : List String :=
  ["## Bundles", "",
   "A bundle is a name for several fields: `\\usepackage[vocab=analysis]{leanify}` reads an",
   "article with all of them, and `vocab=math` with every field (`vocab=general`, the default, has",
   "every field but those with `[0,1]` as a type of its own). The realms are the bundles",
   "that `math` is made of. No two fields of a bundle give a phrase different meanings,",
   "except a notion whose meanings take arguments of different types, which the types decide",
   "(`lake exe glossary --bundles` checks this).", ""] ++
  bundleTree "math" 0 ++ [""] ++
  ["| Bundle | Made of | Its fields |", "| --- | --- | --- |"] ++
  Fields.bundles.map (fun (b, ms) =>
    s!"| `{b}` | {", ".intercalate (ms.map fun m => s!"`{m}`")} | {", ".intercalate ((Fields.expand [b]).map fun f => s!"`{f}`")} |") ++ [""]

/-- `glossary --bundles`: the phrases that two fields of a bundle read differently (none,
or the exit status is 1), and the notions that the types of their arguments tell apart. -/
def checkBundles : IO UInt32 := do
  let mut bad := 0
  for (b, _) in Fields.bundles do
    let unknown := Fields.unknown [b]
    unless unknown.isEmpty do
      IO.println s!"{b}: unknown field {", ".intercalate unknown}"
      bad := bad + 1
    if Fields.names.contains b then
      IO.println s!"{b}: a bundle and a field have this name"
      bad := bad + 1
    for (p, fs) in Fields.bundleCollisions b do
      IO.println s!"{b}: \"{phraseText p}\" has several meanings (in {", ".intercalate (fs.map Codes.toString)})"
      bad := bad + 1
  -- every field is in `math`, but those that are apart by design (`Fields.apart`)
  let inMath := Fields.expand ["math"]
  let covered (f : String) : Bool :=
    inMath.contains f || Fields.apart.contains f || inMath.any fun g => ((Fields.includes.lookup g).getD []).contains f
  for f in Fields.names do
    unless covered f do
      IO.println s!"math: the field {f} is in no realm"
      bad := bad + 1
  -- `general` is `math` without the fields for which `[0,1]` is a type of its own, in the same order
  let ownInterval := Fields.expand ["dependence"]
  let general := Fields.expand ["general"]
  unless general == inMath.filter (!ownInterval.contains ·) do
    let missing := inMath.filter fun f => !general.contains f && !ownInterval.contains f
    let extra := general.filter fun f => !inMath.contains f || ownInterval.contains f
    IO.println s!"general: not the fields of math without those of dependence, in their order (missing: {", ".intercalate missing}; \
      not of math: {", ".intercalate extra})"
    bad := bad + 1
  for (p, fs) in Fields.bundleOverloads "math" do
    IO.println s!"math: \"{phraseText p}\" has a meaning for each type of its arguments (in {", ".intercalate (fs.map Codes.toString)})"
  if bad == 0 then IO.println s!"{Fields.bundles.length} bundles: no phrase with several meanings"
  pure (if bad == 0 then 0 else 1)

/-- A type of the core language as Lean, with the Lean types that the vocabulary names for
its base types. -/
def leanTy (V : Vocab) : Ty → String
  | .real => "ℝ"
  | .prop => "Prop"
  | .fn a b => s!"({leanTy V a} → {leanTy V b})"
  | .base k => s!"({Codes.toString (V.typeLean.getD k ([], [])).1})"
  -- (a constant written for every type: its parameters are the types `α`, `β`)
  | .par j => ["α", "β", "γ"].getD j s!"α{j}"
  | .kind _ => "Type"
  | .tvar n => s!"T{n}"
  | .tcon c => ((V.tycons[c]?).map fun x => Codes.toString x.lean).getD s!"C{c}"
  | .tapp f a => s!"({leanTy V f} {leanTy V a})"

/-- The number of type parameters of a type (`par 0`, …, `par (n-1)`). -/
def parCount : Ty → Nat
  | .par j => j + 1
  | .fn a b | .tapp a b => max (parCount a) (parCount b)
  | _ => 0

/-- `glossary --models`: a Lean file that states, for every field, that each Lean
declaration the vocabulary names has the type the vocabulary gives its constant, and that
each type has the element named for it. Building it checks the Mathlib side of the
vocabulary without an article (`tests/ModelsCheck/Check.lean`). -/
def modelsFile : List String :=
  let fields := ("core", Vocab.core) :: Fields.all
  let modules := (fields.flatMap fun (_, V) => V.modules.map Codes.toString).eraseDups
  let checks := fields.foldl (fun (acc : List String × List String) (n, V) =>
    let named (c : Codes) : Bool := !c.isEmpty && !Vocab.isDeclaredName c
    let tys := V.typeLean.filterMap fun (t, d) =>
      if named t && named d then some s!"example : {Codes.toString t} := {Codes.toString d}" else none
    let cs := (List.range V.consts.length).filterMap fun i =>
      let l := V.constLean.getD i []
      -- (a constant whose type names a base type without a Lean type is not checked)
      let rec ok : Ty → Bool
        | .base k => named (V.typeLean.getD k ([], [])).1
        | .fn a b => ok a && ok b
        | _ => true
      let t := V.consts[i]!
      -- (a constant of an indexed sort, whose Lean meaning has the indices as arguments of
      -- its own: checked by the claims of its test article, not here)
      if [w!"guard", w!"guard2", w!"guard1", w!"indexed", w!"identity", w!"hom op", w!"hom unop", w!"hom first", w!"hom second", w!"hom pair", w!"nat prod"].contains (V.constIncl.getD i []) then
        (if named l then some s!"example := @{Codes.toString l}" else none)
      else if !(named l && ok t) then none
      -- (a constant written for every type: for all types, with the classes it needs)
      -- (also a relation of types, whose type is a statement: its types are in its classes)
      else if (((V.constNeeds.lookup i).getD []).map parCount).foldl max (parCount t) > 0 then
        -- (the type parameters of its type and of the classes it needs: the scalars of a
        -- linear map are in its classes alone)
        let np := (((V.constNeeds.lookup i).getD []).map parCount).foldl max (parCount t)
        let pars := " ".intercalate ((List.range np).map fun j => "{" ++ leanTy V (.par j) ++ " : Type}")
        let needs := " ".intercalate (((V.constNeeds.lookup i).getD []).map fun c => "[" ++ leanTy V c ++ "]")
        some s!"example : ∀ {pars} {needs}, {leanTy V t} := @{Codes.toString l}"
      else some s!"example : {leanTy V t} := {Codes.toString l}"
    -- the classes: each is one, gives what the table says, and has its numerals
    -- (a class at the type `α`, with the types it takes before it: `NormedSpace ℝ α`)
    let at_ (x : TyCon) : String :=
      " ".intercalate ([Codes.toString x.lean] ++ x.args.map (leanTy V) ++ ["α"])
    -- (a sort of the vocabulary without a type argument, `Scheme`: a class that a constant of the
    -- role `built class` names alone, as `Elab.ensureBuiltSort` reads it; it is a type, in `Type 1`)
    -- (or a sort indexed by an object of one, the points of a scheme: its guard `guard1` names it)
    let bare : List Nat := (V.constIncl.zipIdx.filter fun (r, _) => [w!"built class", w!"guard1"].contains r).filterMap fun (_, i) =>
      match V.consts.getD i .prop with
      | .tapp _ (.tcon k) => some k
      | .fn (.tcon k) _ => some k
      | _ => none
    -- (and one that the type of a constant names by itself, `a ZFC set`: no type is its argument)
    let rec alone : Ty → List Nat
      | .tcon k => [k]
      | .fn a b => alone a ++ alone b
      | .tapp (.tcon _) a => alone a
      | .tapp f a => alone f ++ alone a
      | _ => []
    let bare := (bare ++ V.consts.flatMap alone).eraseDups
    let cls := V.tycons.zipIdx.flatMap fun (c, k) =>
      if bare.contains k then ["example : Type _ := " ++ Codes.toString c.lean] else
      let L := at_ c
      -- (a class over another type of the article, `Module β α`: that type and its classes)
      let other := if c.args.any Ty.hasPar then
          -- (every other type that the class takes: `Pairs β γ α` has two)
          let n := (c.args.map parCount).foldl max 2 - 1
          " ".intercalate ((List.range n).map fun j =>
            "{" ++ leanTy V (.par (j + 1)) ++ " : Type}") ++ " " ++ " ".intercalate ((c.argNeeds.filter fun g => !(((V.tycons[g]?).map fun x => x.args.any Ty.hasPar).getD false)).map fun g => "[" ++ ((V.tycons[g]?).map fun x =>
              -- (with the class's own arguments: a class over the real numbers, `NormedSpace ℝ β`)
              " ".intercalate ([Codes.toString x.lean] ++ x.args.map (leanTy V) ++ ["β"])).getD "" ++ "]") ++ " " ++
          -- (of a class that names two other types, `SlashAction γ β α`: what it asks of the other
          -- types is said of the second as well, and a class over another type that it asks,
          -- `TypeFamilyOf β γ`, is said of the second over the first)
          (if n < 2 then "" else if n == 2 && c.prop then
            -- (a property over two other types, `IsScalarTower γ β α`: what it asks of the first is
            -- over the second, `Algebra γ β` with what that needs, as `Doc.kindPhrase?` reads it)
            " ".intercalate (c.argNeeds.filterMap fun g => (V.tycons[g]?).map fun x =>
              if x.args == [.par 1] then
                " ".intercalate ((x.needs.filterMap fun h => (V.tycons[h]?).map fun z => "[" ++ Codes.toString z.lean ++ " β]") ++
                  (x.argNeeds.filterMap fun h => (V.tycons[h]?).map fun z => "[" ++ Codes.toString z.lean ++ " γ]") ++
                  ["[" ++ Codes.toString x.lean ++ " γ β]"])
              else "[" ++ Codes.toString x.lean ++ " β]") ++ " "
          else if n == 2 then
            " ".intercalate (c.argNeeds.filterMap fun g => (V.tycons[g]?).map fun x =>
              if x.args == [.par 1] then "[" ++ Codes.toString x.lean ++ " β γ]" else "[" ++ Codes.toString x.lean ++ " γ]") ++ " "
          -- (of a class that names three or more, the ring and two modules of `MNTensorOf β γ α3 α`:
          -- the first has the classes that it asks without another type, each other one the
          -- classes over the first, with what they need, `[AddCommGroup γ] [Module β γ]`)
          else
            " ".intercalate ((List.range (n - 1)).flatMap fun j =>
              let y := leanTy V (.par (j + 2))
              c.argNeeds.filterMap fun g => (V.tycons[g]?).bind fun x =>
                if x.args == [.par 1] then
                  some (" ".intercalate ((x.needs.filterMap fun h => (V.tycons[h]?).map fun z =>
                    "[" ++ Codes.toString z.lean ++ " " ++ y ++ "]") ++ ["[" ++ Codes.toString x.lean ++ " β " ++ y ++ "]"]))
                -- (no class over the first is asked: the three are categories, `RDCommaOf β γ α3 α`)
                else if c.argNeeds.any fun h => (V.tycons[h]?).any fun z => z.args == [.par 1] then none
                else some ("[" ++ Codes.toString x.lean ++ " " ++ y ++ "]")) ++ " ")
        else ""
      -- (what it needs, with what that needs: `Module.Finite β α` needs `Module β α`, which
      -- needs `AddCommGroup α`)
      let rec allNeeds : Nat → List Nat → List Nat
        | 0, gs => gs
        | f + 1, gs => (gs.flatMap fun g => allNeeds f (((V.tycons[g]?).map (·.needs)).getD []) ++ [g]).eraseDups
      -- (a structure that another of them gives is not bound a second time: `NormedRing α`
      -- gives the `Ring α` that `StarRing α` needs)
      let all := allNeeds 4 c.needs
      let all := all.filter fun g => !(all.any fun h => h != g && (V.classesFrom h).contains g)
      -- (what a class over the real numbers needs is over them too: `Module ℝ α`)
      let needAt (x : TyCon) : String :=
        if x.args.any Ty.hasPar && !c.args.isEmpty && !(c.args.any Ty.hasPar) then at_ { x with args := c.args } else at_ x
      let needs := other ++ " ".intercalate (all.map fun g => "[" ++ ((V.tycons[g]?).map needAt).getD "" ++ "]")
      -- (a property over two other types needs its structures over another type over the second
      -- too, `Module γ α` beside `Module β α`)
      let needs := if c.prop && (c.args.map parCount).foldl max 2 - 1 == 2 then
          needs ++ " " ++ " ".intercalate (c.needs.filterMap fun g => (V.tycons[g]?).bind fun x =>
            if x.args == [.par 1] then some ("[" ++ Codes.toString x.lean ++ " γ α]") else none)
        else needs
      [if c.prop then "example {α : Type} " ++ needs ++ " : Prop := " ++ L
       -- (a structure whose fields are types, a category with its morphisms, is in `Type 1`)
       else "example {α : Type} " ++ needs ++ " : Type _ := " ++ L] ++
      -- (a property of a type is a class of Lean too: a statement binds it as an instance)
      (if c.prop then ["example {α : Type} " ++ needs ++ (if needs.isEmpty then "" else " ") ++ "[" ++ L ++ "] : True := trivial"] else []) ++
      -- (the binders of a structure of the class: what it needs, then itself)
      let binders := (if needs.isEmpty then "" else needs ++ " ") ++ "[" ++ L ++ "]"
      (c.gives.map fun g => "example {α : Type} " ++ binders ++ " : " ++
        ((V.tycons[g]?).map at_).getD "" ++ " := inferInstance") ++
      (c.numerals.map fun n => "example {α : Type} " ++ binders ++ " : α := " ++ toString n)
    -- the classes of the other types (`ℝ` is a field)
    let tcs := V.tyClasses.flatMap fun (_, ks) => ks.map fun c => s!"example : {leanTy V c} := inferInstance"
    -- the theorems that say a subset with a structure in Mathlib's terms: each is there
    -- (the translator reads its statement, and applies it where it fits)
    let sts := V.constStruct.filterMap fun c => if named c then some s!"example := @{Codes.toString c}" else none
    -- the theorems of the types built from types: each is there
    -- (a constant may have several theorems, in their order)
    let bts := (V.constBuilt.flatMap fun c => (c.splitOn 32).filter (!·.isEmpty)).filterMap fun c =>
      if named c then some s!"example := @{Codes.toString c}" else none
    let cs := cs ++ cls ++ tcs ++ sts ++ bts
    -- (a field that comes with another states the other's constants again: once is enough)
    let fresh := (tys ++ cs).filter fun l => !acc.2.contains l
    if fresh.isEmpty then acc else (acc.1 ++ ["", s!"/-! ## `{n}` -/", ""] ++ fresh, acc.2 ++ fresh)) ([], [])
  modules.map (s!"import {·}") ++
  ["", "/-! # The Lean meanings of the vocabulary have the types the vocabulary gives them",
   "", "Generated by `lake exe glossary --models`; do not edit by hand. For every field: each type",
   "of the vocabulary with the element named for it, and each constant with its type; for the",
   "classes of types that a sentence binds: that each is one, what it gives, and its numerals;",
   "for a subset with a structure: the theorem that says it in Mathlib's terms; for a type",
   "built from a type: the theorem that gives Mathlib's type with its map. -/",
   "", "-- (most of these meanings are not computable: none is compiled)", "noncomputable section",
   "-- (a class that takes another as a parameter, `[IsDomain α] [IsDiscreteValuationRing α]`, is no overlap)",
   "set_option linter.overlappingInstances false"] ++
  checks.1 ++ ["", "end"]

/-! ## The printed names -/

/-- The sign that stands for argument `k` of a constant in the check of the names. No name
of a vocabulary has it. -/
def argSign (k : Nat) : String := "\\arg" ++ String.singleton (Char.ofNat (65 + k))

/-- The parts of a reading without the braces and spaces that do not show in print. -/
partial def shownParts (ps : List NamePart) : List NamePart :=
  ps.flatMap fun p => match p with
    | .group b => shownParts b
    | .sign " " => []
    | .script m _ b => [.script m true (shownParts b)]
    | .command c as => [.command (if c == "\\mathrm" then "\\operatorname" else c) (as.map shownParts)]
    | p => [p]

/-- The parts of a reading as a text, without the dots and spaces of its products: `a\cdot b` and `a\,b` say the same. -/
partial def partsText (ps : List NamePart) : String := String.join <| ps.map fun p => match p with
  | .place k => s!"#{k + 1}"
  | .sign s => if ["\\cdot", "\\,", "\\;", "\\:", "\\ "].contains s then "" else s
  | .script m _ b => String.singleton m ++ "{" ++ partsText b ++ "}"
  | .group b => partsText b
  | .command c as => c ++ String.join (as.map fun a => "{" ++ partsText a ++ "}")

/-- Whether a sign beside the sum `s+t` or the product `s\,t` takes one of its terms away: `s+t\cdot u`, `s\,t^{-1}`. -/
partial def takenApart (op s t : String) (ps : List NamePart) : Bool :=
  here none ps || ps.any fun p => match p with
    -- (`C^{\ast s\,t}`: the sign says what the script is)
    | .script _ _ (.sign x :: b) => takenApart op s t (if op == "+" || (operatorStrength x).isNone then .sign x :: b else b)
    | .script _ _ b => takenApart op s t b
    | .command _ as => as.any (takenApart op s t)
    | _ => false
where
  here (before : Option NamePart) : List NamePart → Bool
    -- (the sign after `\left` opens, also in `\left]s,t\right[`)
    | .sign "\\left" :: .sign _ :: r => here (some (.sign "(")) r
    | .sign a :: .sign o :: .sign b :: r =>
      if a == s && o == op && b == t then !(before.all left && r.head?.all right)
      else here (some (.sign a)) (.sign o :: .sign b :: r)
    -- (the script of a sign is part of the sign: `\le_v`)
    | .script m f b :: r => here (if before.any (fun p => between p || big p) then before else some (.script m f b)) r
    | p :: r => here (some p) r
    | [] => false
  big (p : NamePart) : Bool := p matches .sign "\\sum" | .sign "\\prod"
  between : NamePart → Bool
    | .sign x => relationSigns.contains x || [",", ";", ":", "|", "\\|", "\\colon", "+", "\\bigm", "\\mid"].contains x
    | .command c _ => relationCommand c
    | _ => false
  left (p : NamePart) : Bool :=
    between p || match p with
      | .sign x => openingSigns.contains x || ["\\bigl", "\\Bigl"].contains x || (op != "+" && (x == "-" || big p))
      | _ => false
  right (p : NamePart) : Bool :=
    between p || match p with
      | .sign x => closingSigns.contains x || ["-", "\\bigr", "\\Bigr", "\\right"].contains x || (op != "+" && ["\\,", "\\cdot"].contains x)
      | _ => false

/-- Whether what is said with all arguments of a constant of this type is a statement. -/
def statement : Ty → Bool
  | .fn _ b => statement b
  | t => t == .prop

/-- The parameters of a type in the order in which they occur. -/
def parOrder (acc : List Nat) : Ty → List Nat
  | .par j => if acc.contains j then acc else acc ++ [j]
  | .fn a b | .tapp a b => parOrder (parOrder acc a) b
  | _ => acc

/-- A type with its parameters numbered in the order `o`. -/
def renamePars (o : List Nat) : Ty → Ty
  | .par j => .par (o.idxOf j)
  | .fn a b => .fn (renamePars o a) (renamePars o b)
  | .tapp a b => .tapp (renamePars o a) (renamePars o b)
  | t => t

/-- A type as a pattern: a parameter with its number, of which the constant may ask a class (`classy`), or a sign with its parts. -/
inductive TyPat where
  | hole (n : Nat) (classy : Bool)
  | node (s : String) (as : List TyPat)
  deriving Inhabited, BEq

/-- The pattern of a type of the vocabulary `V`; the parameters get the numbers `2 j + side`,
so that two constants have none in common. `classy`: the parameters of which the constant asks a class. -/
def tyPat (V : Vocab) (classy : List Nat) (side : Nat) : Ty → TyPat
  | .par j => .hole (2 * j + side) (classy.contains j)
  | .fn a b => .node "→" [tyPat V classy side a, tyPat V classy side b]
  | .tapp f a => .node "@" [tyPat V classy side f, tyPat V classy side a]
  | t => .node (leanTy V t) []

/-- Whether two rows of types have a common case, with the choices `σ` made so far. A type of functions or of statements has no class of
its own, and is no case of a parameter that needs one. -/
partial def commonCase (σ : List (Nat × TyPat)) : List (TyPat × TyPat) → Bool
  | [] => true
  | (a, b) :: r =>
    match value a, value b with
    | .hole i c, .hole j d =>
      commonCase (if i == j then σ else if d then (i, .hole j d) :: σ else (j, .hole i c) :: σ) r
    | .hole i c, b | b, .hole i c => !within i b && !(c && bare b) && commonCase ((i, b) :: σ) r
    | .node s as, .node t bs => s == t && as.length == bs.length && commonCase σ (as.zip bs ++ r)
where
  value : TyPat → TyPat
    | .hole i c => match σ.find? (·.1 == i) with | some (_, t) => value t | none => .hole i c
    | t => t
  within (i : Nat) (t : TyPat) : Bool := match value t with
    | .hole j _ => i == j
    | .node _ as => as.any (within i)
  bare : TyPat → Bool
    | .node s _ => s == "→" || s == "Prop"
    | _ => false

/-- Constants of several vocabularies that are one notion, and share a printed name (their
Lean names, without `Leanify.` and `Types.`). -/
def oneNotion : List (List String) :=
  [["quotKerZero", "quotKer", "kerZero", "kerOf"],
   ["QNAddSubsemigroupEvenOf", "QNAddSubgroupEvenOf", "QNAddSubmonoidEvenOf"],
   ["QNSubsemigroupSquareOf", "QNSubgroupSquareOf", "QNSubmonoidSquareOf"],
   ["VZpowOf", "VNatPowOf", "npow"], ["FunCommute2Of", "FunCommuteOf"],
   ["IsCompleteIn", "IsCompleteSet"], ["JCWholeSetOf", "QCWholeSetOf"],
   ["KNFiniteSupportOf", "HasFiniteSupportMap"], ["KSMvPSConstantCoeffFOf", "KSMvPSConstantCoeffOf"],
   ["MNdfEraseOf", "MNfsEraseOf"], ["MNdfFilterOf", "MNfsFilterOf"],
   ["MNdfNeLocusOf", "MNfsNeLocusOf"], ["MNdfSupportOf", "MNfsSupportOf", "supportOf"],
   ["MapFactorsThroughOf", "FactorsThroughOf"],
   ["OZPreservesCofilteredLimitsOf", "ZPreservesCofilteredLimitsOf"],
   ["QNAddSubmonoidSumSqOf", "QNSubsemiringSumSqOf"],
   ["QNSubalgebraAlgebraicClosureOf", "ZAlgebraicClosureOf"],
   ["VDComposesToZeroOf", "VZComposesToZeroOf"],
   ["VZPreservesPullbacksOfInclusionsOf", "ZPreservesPullbacksOfInclusionsOf"],
   ["VZsmulOf", "VNsmulOf", "VTorsorActOf", "actOf", "smulOf", "smul"], ["WNFLogHeight1Of", "WPFLogHeight1Of"],
   ["WNFLogHeightOf", "WPFLogHeightOf"], ["WNFMulHeight1Of", "WPFMulHeight1Of"],
   ["WNFMulHeightOf", "WPFMulHeightOf"], ["XIsUniversalColimitPointOf", "OZUniversalColimitPointOf"],
   ["XIsVanKampenColimitPointOf", "OZVanKampenColimitPointOf"], ["ZSelfAdjointOf", "IsSelfAdjointOf"],
   ["finInf1Of", "finInfOf"], ["UNatHomOf", "HomOf"], ["UNatIsIsoOf", "IsIsoOf"],
   ["SMultisetCardMSSOf", "SMultisetCardOf"], ["SListLengthLLOf", "SListLengthOf"],
   ["KNWithTopLeOf", "KNWithBotLeOf", "KSENNLeOf", "KSENatLeOf", "KTERealLeOf", "le"],
   ["KNWithTopLtOf", "KNWithBotLtOf", "KSENNLtOf", "KSENatLtOf", "KTERealLtOf", "lt"],
   ["VZProdHomPairOf", "VZFunctorPairOf", "pairOf"],
   ["KNFinsuppValueOf", "KNMultiIndexValueOf", "VZFunCatObjOf", "VZFunCatMapOf", "UFunctorObjOf", "UFunctorMapOf"],
   ["UOpObjOf", "UUnopObjOf", "UHomOpOf", "UHomUnopOf", "UFunctorOpOf"],
   ["IsLinear", "IsLinearOver"], ["inner", "innerOver"], ["IsIrreducibleOf", "IsIrreduciblePoly"],
   ["PrimrecMapOf", "PNatPrimrecOf"], ["NonTorsionWeightOf", "NonTorsionWeightFam"],
   ["LieIsRegularOf", "LieModuleIsRegularOf"], ["intMultichooseOf", "ringMultichooseOf"],
   ["GradedSMulFam", "GradedSMulFamB"], ["ZIsAdicCompleteOf", "QNAdicCompleteIdealOf"],
   ["ZIsPrecompleteOf", "QNAdicPrecompleteIdealOf"], ["KTAnalyticAtOf", "AnalyticAtOf"],
   ["star", "conjTransposeOf"], ["modByMonicOf", "euclRemOf"], ["OZPushoutProductOf", "OXPushoutProductOf"],
   ["KSENNOfRealOf", "KSENatOfRealOf", "KTERealOfRealOf"], ["KSENNTopOf", "KSENatTopOf", "KTERealTopOf"]]

/-- Constants that share a printed name, and whose types have a common case that no article has:
no type has the classes of both (a family of matrices that is an object of a category). -/
def apart : List (List String) :=
  [["nilpotentExpOf", "KTERealExpOf"], ["cfcAbsOf", "KTERealAbsOf"],
   ["IsLinearSetOf", "IsLinear", "IsLinearOver"], ["IsLinearIndep", "LinIndepFam"],
   ["IsLocIntegerOf", "JFIsIntegerOf"], ["jordanHolderIsoOf", "LZSchemeIsoRelOf"],
   ["IsIndecomposableMatB", "IndecomposableObj"], ["XCounitOf", "VYComonCounitOf"],
   ["XAntipodeOf", "VYHopfAntipodeOf"], ["KNMultiIndexUnitOf", "tensorUnitOf"],
   ["MNtmulOf", "tensorObjOf"], ["MNcomulOf", "VYComonComulOf"], ["MNmulMapOf", "VYMonMulOf"],
   ["IsPrimitivePoly", "IsPrimitiveElemOver"], ["UObjIsoClosureOf", "UMorphIsoClosureOf"]]

/-- `glossary --names`: the author compares the reading with the text, and a constant is in
it by its printed name. So every constant is printed here with signs as arguments. The exit
status is 1 if the reading leaves out an argument, or a type that no argument shows; if a
sign beside an argument takes a sum or a product apart; if a power of the constant, or a sum
that begins with it, reads as something else; or if two notions with arguments of the same
types have the same reading. -/
def checkNames : IO UInt32 := do
  let gs : PrintNames := { name := fun _ => "?" }
  -- (a reading with the types of its arguments, and the constants with it: their field and Lean name)
  let mut seen : Std.HashMap String (List (String × String)) := {}
  -- (a reading, and the constants with it: their field and Lean name, and the types as patterns)
  let mut rows : Std.HashMap String (List (String × String × (Nat → List TyPat))) := {}
  let mut done : Std.HashSet String := {}
  let mut bad := 0
  for (f, V) in ("core", Vocab.core) :: Fields.all do
    let mut needs : Std.HashMap Nat (List Ty) := {}
    for (i, ns) in V.constNeeds do needs := needs.insert i ns
    let cs := { V.printNames with needs := fun i => (needs.get? i).getD [] }
    for i in List.range V.consts.length do
      let t := cs.type i
      let ts := t.argTypes
      let n := ts.length
      let np := ((cs.needs i).map parCount).foldl max (parCount t)
      let tys := (List.range np).map Ty.tvar
      let shown := ts.foldl parOrder []
      let types := " → ".intercalate ((ts ++ (if n == 0 then [t] else [])).map fun a => leanTy V (renamePars shown a))
      let id := s!"{cs.lean i}|{cs.name i}|{types}"
      if done.contains id then continue
      done := done.insert id
      let term (tys : List Ty) (as : List Tm) : Tm := as.foldl Tm.app (if np == 0 then .const i else .constAt i tys)
      let print (t : Tm) : String := t.texCore { cs with several := [i] } gs ((List.range (n + 1)).map argSign)
      let read (tys : List Ty) (as : List Tm) : String := print (term tys as)
      let as := (List.range n).map Tm.loc
      let r := read tys as
      let mut faults : List String := []
      if ((r.replace "\\#" "").replace "\\@" "").any fun c => c == '#' || c == '@' then
        faults := faults ++ ["has a sign of the vocabulary"]
      for k in List.range n do
        if (r.splitOn (argSign k)).length < 2 then faults := faults ++ [s!"leaves out argument {k + 1}"]
        for (op, w, a) in [("+", "sum", Tm.add (.loc k) (.loc n)), ("\\,", "product", .mul (.loc k) (.loc n))] do
          let with_ := read tys (as.set k a)
          if takenApart op (argSign k) (argSign n) (shownParts (nameParts with_)) then
            faults := faults ++ [s!"takes a {w} as argument {k + 1} apart, {with_}"]
      -- (a statement has no powers)
      unless statement t do
        let outer (t : Tm) : List NamePart := outerSigns (shownParts (nameParts (print t)))
        let square := Tm.powNat (term tys as) 2
        if (outer square).length > 1 then faults := faults ++ [s!"has no parentheses in a power, {print square}"]
        let sum := Tm.add (term tys as) (.loc n)
        let goesOn := match outer sum with
          | .sign x :: p :: r => (x == "\\sum" || x == "\\prod") && (p :: r).any (· matches .sign "+") && !(p matches .sign "+")
          | _ => false
        if goesOn then faults := faults ++ [s!"has no parentheses in front of a sum, {print sum}"]
      for j in List.range np do
        if !shown.contains j && read (tys.set j (.tvar np)) as == r then
          faults := faults ++ [s!"leaves out the type {leanTy V (.par j)}"]
      if (cs.name i).isEmpty && (match t with | .fn _ .prop => true | _ => false) then
        faults := faults ++ ["has no word for the statement"]
      for w in faults do
        IO.println s!"{f}: the reading {r} of {cs.lean i} {w}"
        bad := bad + 1
      unless (cs.name i).isEmpty do
        let text := partsText (shownParts (nameParts r))
        let key := text ++ "\t" ++ types
        seen := seen.insert key ((f, cs.lean i) :: (seen.get? key).getD [])
        -- (the signs of the operations are those of every type)
        unless ["+", "-", "\\cdot", "/", "^"].contains (cs.name i) do
          let classy := (cs.needs i).foldl parOrder []
          let row := fun side => (if n == 0 then [t] else ts).map (tyPat V classy side)
          rows := rows.insert text ((f, cs.lean i, row) :: (rows.get? text).getD [])
  -- the operations and functions that every article has
  let one := [Tm.app (.prim .floor) (.loc 0), .app (.prim .ceil) (.loc 0), .app (.prim .factorial) (.loc 0), .abs (.loc 0), .neg (.loc 0)] ++
    [RealFn.exp, .log, .sin, .cos, .tan].map fun f => .app (.prim (.realFn f)) (.loc 0)
  let two := [Prim.min, .max, .zpow, .rpow, .binom].map (fun p => Tm.app (.app (.prim p) (.loc 0)) (.loc 1)) ++
    [.add (.loc 0) (.loc 1), .sub (.loc 0) (.loc 1), .mul (.loc 0) (.loc 1), .div (.loc 0) (.loc 1)]
  for (t, types) in one.map (·, "ℝ") ++ two.map (·, "ℝ → ℝ") do
    let r := t.texCore Vocab.core.printNames gs ((List.range 3).map argSign)
    let key := partsText (shownParts (nameParts r)) ++ "\t" ++ types
    seen := seen.insert key (("every article", r) :: (seen.get? key).getD [])
  let short (l : String) : String := (l.replace "Leanify." "").replace "Types." ""
  for (key, xs) in seen.toList do
    let ls := (xs.map fun (_, l) => short l).eraseDups
    if ls.length > 1 && !(oneNotion.any fun g => ls.all g.contains) then
      IO.println s!"{key.replace "\t" " of "}: one reading for {", ".intercalate (xs.map fun (f, l) => s!"{l} ({f})")}"
      bad := bad + 1
  -- (types that differ, but have a common case: `\operatorname{supp}(f)(x)` of `f : α → β` and of `f : α → α`)
  for (text, xs) in rows.toList do
    let mut told : List (String × String) := []
    for ((f, l, p), (g, m, q)) in xs.zipIdx.flatMap fun (x, k) => (xs.drop (k + 1)).map (x, ·) do
      let (a, b) := (short l, short m)
      if a != b && (f == g || f == "core" || g == "core") && !(told.contains (a, b)) &&
          !((oneNotion ++ apart).any fun g => g.contains a && g.contains b) then
        let (as, bs) := (p 0, q 1)
        if as.length == bs.length && commonCase [] (as.zip bs) then
          told := (a, b) :: told
          IO.println s!"{text}: one reading for {l} ({f}) and {m} ({g}), whose types have a common case"
          bad := bad + 1
  if bad == 0 then IO.println s!"{done.size} constants: each reading shows all arguments, and is the reading of one notion"
  pure (if bad == 0 then 0 else 1)

def main (args : List String) : IO UInt32 := do
  if args == ["--bundles"] then return ← checkBundles
  if args == ["--names"] then return ← checkNames
  if args == ["--models"] then
    IO.println ("\n".intercalate modelsFile)
    return 0
  let lines := ["# Glossary of the vocabulary", "",
    "Generated by `lake exe glossary` from `Leanify.Fields.all`; do not edit by hand.",
    "An article chooses its fields with `\\usepackage[vocab={…}]{leanify}`",
    "(`docs/vocabulary.md`). `$x$` is the object a noun or adjective is about;",
    "`$a$`, `$b$`, … are the arguments of a notion.", ""] ++
    bundleSection ++
    fieldSection "core" Vocab.core ++ Fields.all.flatMap (fun (n, V) => fieldSection n V)
  IO.println ("\n".intercalate lines)
  pure 0
