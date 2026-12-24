import Leanify.Library.Fields

/-! `lake exe glossary > docs/glossary.md` writes the glossary of the vocabulary:
every phrase of every field, with its type and meaning. -/

open Leanify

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

def main (args : List String) : IO UInt32 := do
  if args == ["--bundles"] then return ← checkBundles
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
