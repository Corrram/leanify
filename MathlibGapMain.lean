import Lean

/-! `lake exe mathlibgap`: the raw data of the inventory of what Mathlib has and the vocabulary
does not (`scripts/mathlib_gap.py` joins it, docs/mathlib-gap.md).

* `mathlibgap mathlib OUT.jsonl`: every definition, structure, class and inductive type of
  Mathlib's mathematical folders, with its module, kind, signature, the heads of the types of
  its explicit arguments and of its result, the classes it asks for, the first paragraph of its
  docstring, and how many statements of Mathlib mention it. Theorems, instances, deprecated
  and generated declarations and the folders `Tactic`, `Lean`, `Util`, `Testing`,
  `Deprecated`, `Init`, `Control`, `Std` are left out. Mathlib is loaded at the server
  level (public declarations with their docstrings), which needs every module's `.olean`,
  `.olean.server` and `.ir`, not its proofs.
* `mathlibgap leanify CHECK.lean OUT.jsonl`: the Mathlib declarations that the vocabulary
  means. `CHECK.lean` is `tests/ModelsCheck/Check.lean` (`lake exe glossary --models`), which
  names every Lean declaration that a field names, fully qualified; with the definitions of
  `Leanify.Denote` (the meanings of the core terms), each that is Leanify's own is followed
  through its type and value to the Mathlib declarations it is made of. The environment is
  every module of `Leanify`.

Run both with `lake exe mathlibgap …` from the root of the repository (the search path of the
packages). The environment is loaded when
the program runs, so the program itself does not import Mathlib. -/

open Lean Meta

namespace MathlibGap

/-- The top folders of Mathlib that hold no mathematical objects. -/
def excludedTop : List String :=
  ["Tactic", "Testing", "Util", "Lean", "Deprecated", "Init", "Control", "Std"]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

def isMathlibModule (m : Name) : Bool :=
  match m.components with
  | top :: sub :: _ => top == `Mathlib && !excludedTop.contains sub.toString
  | _ => false

/-- Extra helpers made when Lean elaborates an inductive declaration. Keep the
raw entries for comparison. Check the parent and sibling in the environment so
that a similar name in an ordinary namespace is insufficient. -/
def inductiveHelper (env : Environment) (n : Name) : Bool := Id.run do
  let .str p suffix := n | return false
  let parent := if suffix == "go" then p.getPrefix else p
  unless suffix == "ctorIdx" || suffix == "noConfusionType" ||
      suffix == "ctorElimType" || (suffix == "go" && p == mkBRecOnName parent) do
    return false
  unless (isInductiveCore? env parent).isSome &&
      moduleOf env n == moduleOf env parent do return false
  match suffix with
  | "ctorIdx" => return (isCtorIdxCore? env n).isSome
  | "noConfusionType" => return isNoConfusion env (.str parent "noConfusion")
  | "ctorElimType" => return isAuxRecursor env (mkCtorElimName parent)
  | _ => return isBRecOnRecursor env p

/-- Code that manipulates Lean expressions or runs a tactic, even when it
lives beside mathematical definitions. Use the actual signature of each
declaration, including constructor signatures for structures. -/
def directImplementationKind (env : Environment) (ci : ConstantInfo) : String := Id.run do
  if ci.isUnsafe then return "unsafe"
  let technical (ty : Expr) := ty.getUsedConstants.any fun n =>
    n == `Lean.Expr || n == `Lean.Meta.MetaM || (`Mathlib.Tactic).isPrefixOf n
  if technical ci.type then return "metaprogram"
  if let .inductInfo info := ci then
    if isStructure env ci.name then
      for ctor in info.ctors do
        if let some c := env.find? ctor then
          if technical c.type then return "metaprogram"
  return ""

/-- Include operations on records carrying Lean expressions, such as a
projection from an elaborator result. Only inspect the immediate argument
and result types. -/
def implementationKind (env : Environment) (ci : ConstantInfo) : String := Id.run do
  let direct := directImplementationKind env ci
  unless direct.isEmpty do return direct
  for head in ci.type.getUsedConstants do
    if let some c := env.find? head then
      if isStructure env head && directImplementationKind env c == "metaprogram" then
        return "metaprogram"
  return ""

def isGenerated (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isPrivateName n || isAuxRecursor env n || isNoConfusion env n ||
    Meta.isMatcherCore env n || n.isImplementationDetail

/-- The heads of the type formers in a type: `Set α` gives `Set`, `#`; `Matrix (Fin n) (Fin n) ℝ`
gives `Matrix`, `Fin`, `Fin`, `Real`. A variable that is a type is `#`; `Prop` and `Type` are
the sorts. Arguments that are not types (the `n` of `Fin n`, a ring homomorphism) are skipped. The flag marks the head of a proposition required by a nested function. -/
partial def typeHeads (e : Expr) (guarded : Bool := false) : MetaM (Array (String × Bool)) := do
  let e := e.consumeMData
  -- the wrappers of class parameters and default arguments are transparent
  if e.isAppOfArity ``outParam 1 || e.isAppOfArity ``semiOutParam 1 then
    return ← typeHeads e.appArg! guarded
  if e.isAppOfArity ``optParam 2 || e.isAppOfArity ``autoParam 2 then
    return ← typeHeads e.appFn!.appArg! guarded
  match e with
  | .forallE .. =>
    forallTelescope e fun ys b => do
      let mut acc := #[]
      for y in ys do
        let ty ← inferType y
        acc := acc ++ (← typeHeads ty (← isProp ty))
      return acc ++ (← typeHeads b)
  | .sort u => return #[((if u.isZero then "Prop" else "Type"), false)]
  | _ =>
    let mut acc : Array (String × Bool) :=
      match e.getAppFn with
      | .const c _ => #[(c.toString, guarded)]
      | .fvar _ => #[("#", false)]
      | _ => #[]
    for a in e.getAppArgs do
      let isTy ← try isType a catch _ => pure false
      if isTy then acc := acc ++ (← typeHeads a)
    return acc

def dedup (xs : Array String) : Array String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

def oneLine (s : String) (max : Nat) : String :=
  let s := " ".intercalate (s.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ ""))
  if s.length ≤ max then s else (s.take max).toString ++ "…"

/-- The first paragraph of a docstring. -/
def firstParagraph (d : String) : String :=
  match d.trimAscii.toString.splitOn "\n\n" with
  | p :: _ => oneLine p 300
  | [] => ""

/-- The shape data of a declaration: explicit arguments (each a list of heads, or `hyp` for a
hypothesis), the classes of its instance arguments, its result. -/
def analyze (ci : ConstantInfo) : MetaM Json := do
  forallTelescope ci.type fun xs body => do
    let mut args : Array Json := #[]
    let mut occurrences : Array (String × Bool) := #[]
    let mut classes : Array String := #[]
    let mut implicitTypes : Nat := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      match d.binderInfo with
      | .instImplicit =>
        match d.type.getForallBody.getAppFn with
        | .const c _ => classes := classes.push c.toString
        | _ => pure ()
      | .default =>
        if ← isProp d.type then args := args.push (toJson "hyp")
        else
          let heads ← typeHeads d.type
          occurrences := occurrences ++ heads
          args := args.push (toJson (dedup (heads.map Prod.fst)))
      | _ =>
        if ← isType d.type <||> pure d.type.isSort then implicitTypes := implicitTypes + 1
    let resultHeads ← if body.isSort then
        pure #[((if body.sortLevel!.isZero then "Prop" else "Type"), false)]
      else typeHeads body
    let result := resultHeads.map Prod.fst
    -- A predicate is a restriction only when each occurrence heads a proof
    -- binder, including in function types nested inside the result type.
    let allHeads := occurrences ++ resultHeads
    let other := (allHeads.filter (fun h => !h.2)).map Prod.fst
    let guards := dedup <| (allHeads.filter (fun h => h.2 && !other.contains h.1)).map Prod.fst
    let resultHead := match body.getAppFn with
      | .const c _ => c.toString
      | _ => ""
    let sig ← try pure (oneLine (toString (← ppExpr ci.type)) 300) catch _ => pure ""
    return Json.mkObj [("args", toJson args), ("guards", toJson guards),
      ("classes", toJson (dedup classes)),
      ("result", toJson (dedup result)), ("resultHead", toJson resultHead),
      ("resultIsSort", toJson body.isSort), ("sig", toJson sig)]

/-- The classes of the environment, from the entries of the imported modules (the state of the
extension is not loaded). -/
def classNames (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    let idx : ModuleIdx := i
    for (e : ClassEntry) in classExtension.getModuleEntries env idx do
      s := s.insert e.name
  return s

def kindOf (env : Environment) (classes : NameSet) (ci : ConstantInfo) : String :=
  match ci with
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ =>
    if classes.contains ci.name then "class"
    else if isStructure env ci.name then "structure" else "inductive"
  | .thmInfo _ => "theorem"
  | _ => "other"

/-- The modules on the search path whose proofs (`.olean.private`) are not there, with the
parts that are: Lean reads all three parts of a module unless it is told which there are.
(The public parts of Mathlib suffice for the inventory.) -/
def leanPathDirs : IO (List System.FilePath) := do
  let env := ((← IO.getEnv "LEAN_PATH").getD "").splitOn (System.SearchPath.separator.toString)
    |>.filter (!·.isEmpty) |>.map System.FilePath.mk
  if !env.isEmpty then return env
  -- (Lake no longer sets `LEAN_PATH` for `lake exe` on every platform: the build folders of the
  -- workspace and of its packages, as `lake env` would name them)
  let mut dirs : List System.FilePath := [".lake/build/lib/lean"]
  if ← System.FilePath.isDir ".lake/packages" then
    for e in ← System.FilePath.readDir ".lake/packages" do
      dirs := dirs ++ [e.path / ".lake" / "build" / "lib" / "lean"]
  dirs.filterM fun d => d.isDir

def publicOnly : IO (NameMap ImportArtifacts) := do
  let mut arts : NameMap ImportArtifacts := {}
  for dir in ← leanPathDirs do
    let dir := dir.toString
    for f in ← System.FilePath.walkDir dir do
      if f.extension != some "olean" then continue
      let priv : System.FilePath := f.toString ++ ".private"
      if ← priv.pathExists then continue
      let server : System.FilePath := f.toString ++ ".server"
      let rel := (f.toString.drop (dir.length + 1)).toString
      let mod := (((rel.dropEnd 6).toString.replace "\\" "/").replace "/" ".").toName
      let parts := if ← server.pathExists then #[f, server] else #[f]
      arts := arts.insert mod (.ofArrays #[parts])
  return arts

unsafe def importEnv (mods : Array Name) (level : OLeanLevel) : IO Environment := do
  initSearchPath (← findSysroot) (← leanPathDirs)
  let arts ← if level < .private then publicOnly else pure {}
  -- no extension states (that would run the modules' initializers): constants, docstrings and
  -- deprecations are read from the imported entries
  importModules (mods.map fun m => { module := m }) {} (loadExts := false) (level := level)
    (leakEnv := true) (arts := arts)

def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<mathlibgap>"
    fileMap := default
    maxHeartbeats := 400000 * 1000
    options := ({} : Options).set `pp.deepTerms.threshold (20 : Nat) }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  return a

/-- Names Lean registers as rules for its unifier. These look like predicates
in the inventory. Read the module entries directly since the inventory imports
without initializing the extensions. -/
def registeredUnificationHints (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    for e in Lean.Meta.unificationHintExtension.ext.getModuleEntries env i do
      match e with
      | .global a | .scoped _ a => names := names.insert a.val
  return names

/-- Constructor declarations are distinct from their inductive types. List
public data constructors separately so the original ledger keeps its scope.
A constructor of a proposition is a proof, not a way of building data. -/
def dataConstructorParent? (env : Environment) (ci : ConstantInfo) : Option Name := do
  let .ctorInfo c := ci | none
  let some (.inductInfo parent) := env.find? c.induct | none
  if parent.type.getForallBody == .sort .zero then none else some c.induct

unsafe def constructorsMode (out : System.FilePath) : IO UInt32 := do
  let env ← importEnv #[`Mathlib] .server
  let mut uses : Std.HashMap Name Nat := {}
  let mut ctors : Array (Name × Name × Name × String) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some m := moduleOf env n | continue
    if !isMathlibModule m || isGenerated env n then continue
    for c in ci.type.getUsedConstants do
      if c != n then uses := uses.insert c (uses.getD c 0 + 1)
    let some parent := dataConstructorParent? env ci | continue
    if isGenerated env parent || Linter.isDeprecated env n || Linter.isDeprecated env parent then
      continue
    ctors := ctors.push (n, parent, m, implementationKind env ci)
  let h ← IO.FS.Handle.mk out .write
  for (n, parent, m, kind) in ctors do
    h.putStrLn (Json.mkObj [("name", toJson n.toString), ("parent", toJson parent.toString),
      ("module", toJson m.toString), ("uses", toJson (uses.getD n 0)),
      ("implementationKind", toJson kind)]).compress
  IO.eprintln s!"{ctors.size} public data constructors"
  return 0

unsafe def mathlibMode (out : System.FilePath) : IO UInt32 := do
  let env ← importEnv #[`Mathlib] .server
  let hints := registeredUnificationHints env
  let classes := classNames env
  -- how many statements and definitions of Mathlib mention each declaration
  let mut uses : Std.HashMap Name Nat := {}
  let mut candidates : Array (Name × ConstantInfo × Name) := #[]
  let mut nTheorems := 0
  for (n, ci) in env.constants.map₁.toList do
    let some m := moduleOf env n | continue
    if !isMathlibModule m || isGenerated env n then continue
    -- (a theorem of a module is an axiom in its public part: Mathlib states no axioms)
    if ci matches .thmInfo _ || ci matches .axiomInfo _ then nTheorems := nTheorems + 1
    for c in ci.type.getUsedConstants do
      if c != n then uses := uses.insert c (uses.getD c 0 + 1)
    match ci with
    | .defnInfo _ | .opaqueInfo _ | .inductInfo _ =>
      -- (instances are recognised by their result, a class: scripts/mathlib_gap.py)
      if Linter.isDeprecated env n then continue
      candidates := candidates.push (n, ci, m)
    | _ => pure ()
  IO.eprintln s!"{candidates.size} declarations, {nTheorems} theorems of Mathlib's mathematical folders"
  let h ← IO.FS.Handle.mk out .write
  let mut k := 0
  for (n, ci, m) in candidates do
    k := k + 1
    if k % 5000 == 0 then IO.eprintln s!"  {k}"
    let doc ← findDocString? env n
    let proj := env.getProjectionFnInfo? n
    let shape ← try runMeta env (analyze ci)
      catch e => pure (Json.mkObj [("error", toJson (toString e))])
    let row := Json.mkObj [("name", toJson n.toString), ("module", toJson m.toString),
      ("implementationKind", toJson (if hints.contains n then "metaprogram" else implementationKind env ci)),
      ("inductiveHelper", toJson (inductiveHelper env n)),
      ("kind", toJson (kindOf env classes ci)), ("uses", toJson (uses.getD n 0)),
      ("projOf", toJson (proj.map fun p => if p.fromClass then "class" else "structure")),
      ("doc", toJson ((doc.map firstParagraph).getD "")), ("shape", shape)]
    h.putStrLn row.compress
  IO.eprintln s!"wrote {out}"
  return 0

/-- The identifiers of a Lean file, with the section `## \`field\`` they are in. -/
def identifiers (src : String) : Array (String × String) := Id.run do
  let mut field := ""
  let mut out := #[]
  for line in src.splitOn "\n" do
    if line.startsWith "/-! ## `" then
      field := ((line.drop 8).takeWhile (· ≠ '`')).toString
      continue
    let mut cur := ""
    for c in (line ++ " ").toList do
      if Lean.isIdRest c || c == '.' then cur := cur.push c
      else
        if cur.length > 0 && Lean.isIdFirst cur.front then out := out.push (field, cur)
        cur := ""
  return out

/-- The classes that give notation: an instance of one is a function written as an operator. -/
def notationClasses : List Name :=
  [``Pow, ``HPow, ``Add, ``HAdd, ``Mul, ``HMul, ``Sub, ``HSub, ``Div, ``HDiv, ``Neg, ``Inv,
   ``SMul, ``HSMul, ``Mod, ``HMod, ``Max, ``Min, ``LE, ``LT, `Norm, `Dist, `Inner, `NNNorm,
   `Abs, `Star, `Bracket, ``HAnd, ``HOr, ``Dvd, `HasSubset, `Membership, `Union, `Inter,
   `SDiff, `HasCompl, `Sup, `Inf, `Top, `Bot, `Lattice]

/-- A coercion used in a Leanify definition may project one or more fields of a
Mathlib structure. For example, applying a circle lift uses its underlying order
homomorphism. Follow only the coercion function in the instance constructor.
The next argument proves injectivity and plays no part in the conversion. -/
def coeFields (env : Environment) (body : Expr) (inst : Name) : Array Name := Id.run do
  if (moduleOf env inst).map (·.getRoot) != some `Mathlib then return #[]
  let some ci := env.find? inst | return #[]
  let head := ci.type.getForallBody.getAppFn
  unless head.isConstOf `FunLike || head.isConstOf `DFunLike || head.isConstOf `SetLike do return #[]
  let some v := ci.value? | return #[]
  let mk := v.getLambdaBody
  -- The coercion occupies the first field after the class parameters.
  let (coe, i) ← if mk.isAppOf `DFunLike.mk then pure (`DFunLike.coe, 3)
    else if mk.isAppOf `SetLike.mk then pure (`SetLike.coe, 2)
    else return #[]
  let some fn := mk.getAppArgs[i]? | return #[]
  -- Check that this exact instance is used with a value to convert.
  if (body.find? fun e => e.isAppOf coe && e.getAppNumArgs > i + 1 &&
      e.getAppArgs[i]?.any (·.getAppFn.isConstOf inst)).isNone then return #[]
  return fn.getUsedConstants.filter fun u =>
    (moduleOf env u).map (·.getRoot) == some `Mathlib &&
      (env.getProjectionFnInfo? u).any fun p => !p.fromClass

unsafe def leanifyMode (check out : System.FilePath) : IO UInt32 := do
  -- every module of Leanify that is built
  let root : System.FilePath := ".lake/build/lib/lean"
  let files ← (root / "Leanify").walkDir
  let mods := files.filterMap fun f =>
    if f.extension == some "olean" then
      let rel := (f.toString.drop (root.toString.length + 1)).toString
      some ((((rel.dropEnd 6).toString.replace "\\" "/").replace "/" ".").toName)
    else none
  let env ← importEnv mods .private
  let src ← IO.FS.readFile check
  let mut covered : Std.HashMap Name (String × String) := {}
  let mut seen : Std.HashSet Name := {}
  let mut found := 0
  -- the meanings of the core terms (`| .log => Real.log`) start the walk too
  let mut starts : Array (String × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if moduleOf env n == some `Leanify.Denote && !(ci matches .thmInfo _) then
      starts := starts.push ("core", n)
  for (field, id) in identifiers src do
    starts := starts.push (field, id.toName)
  for (field, n) in starts do
    if !env.contains n then continue
    found := found + 1
    let mut todo := #[(n, n)]
    while !todo.isEmpty do
      let (c, from_) := todo.back!
      todo := todo.pop
      let some m := moduleOf env c | continue
      if m.getRoot == `Leanify then
        if seen.contains c then continue
        seen := seen.insert c
        let some ci := env.find? c | continue
        if ci matches .thmInfo _ then continue
        -- A structure carries its fields in the constructor signature, not in
        -- the type of the inductive declaration itself. Only follow constructors
        -- of structures in the vocabulary, never those of Mathlib dependencies.
        if let .inductInfo info := ci then
          if isStructure env c then
            for ctor in info.ctors do
              todo := todo.push (ctor, c)
        let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
        for u in used do
          todo := todo.push (u, c)
          if let some v := ci.value? then
            for proj in coeFields env v u do
              if !covered.contains proj then
                covered := covered.insert proj (field, u.toString)
      else if m.getRoot == `Mathlib && !covered.contains c then
        covered := covered.insert c (field, if from_ == c then "" else from_.toString)
        -- an instance of a class of notation (`Real.instPow : Pow ℝ ℝ`) is followed one level to
        -- the function it wraps (`Real.rpow`)
        let isNotation := match (env.find? c).map (·.type.getForallBody.getAppFn) with
          | some (.const k _) => notationClasses.contains k
          | _ => false
        if isNotation then
            if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then
              for u in v.getUsedConstants do
                -- (a function that the instance names: no class, structure, field or proof)
                let plain := match env.find? u with
                  | some (.defnInfo _) => !u.isInternalDetail && (env.getProjectionFnInfo? u).isNone
                  | _ => false
                if plain && (moduleOf env u).map (·.getRoot) == some `Mathlib && !covered.contains u then
                  if let .str _ su := u then
                    if !su.startsWith "inst" then covered := covered.insert u (field, c.toString)
  IO.eprintln s!"{found} names of the models check found, {seen.size} declarations of Leanify followed, {covered.size} of Mathlib reached"
  let h ← IO.FS.Handle.mk out .write
  for (c, (field, via)) in covered.toList do
    h.putStrLn (Json.mkObj [("name", toJson c.toString), ("field", toJson field),
      ("via", toJson via)]).compress
  return 0

end MathlibGap

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["constructors", out] => MathlibGap.constructorsMode out
  | ["mathlib", out] => MathlibGap.mathlibMode out
  | ["leanify", check, out] => MathlibGap.leanifyMode check out
  | _ =>
    IO.eprintln "usage: mathlibgap mathlib OUT.jsonl | mathlibgap constructors OUT.jsonl | mathlibgap leanify tests/ModelsCheck/Check.lean OUT.jsonl"
    return 2
