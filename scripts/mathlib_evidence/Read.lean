import Lean

/- Extract references from serialized declarations, without importing modules or running
   initializers. Run each bounded batch in a fresh process to release compacted regions. -/
open Lean

private def emit (fields : Array String) : IO Unit :=
  IO.println (toJson fields).compress

private def readData (path : String) : IO ModuleData := do
  return (← readModuleData path).1

private def findDecl (d : ModuleData) (n : Name) : IO ConstantInfo := do
  match d.constants.find? (·.name == n) with
  | some ci => return ci
  | none => throw <| IO.userError s!"missing declaration {n}"

private def emitDef (tag : String) (d : ConstantInfo) : IO Unit := do
  let .defnInfo v := d | return
  let names := v.value.getUsedConstants
  emit <| #[tag, v.name.toString] ++ names.map (·.toString)

private def article (id ns pin ks defs base : String) : IO Unit := do
  let ns := ns.toName
  -- A batch is one module containing all four stages, with separate namespaces.
  let packed := base.endsWith ".olean"
  let compiled ← readData (if packed then base else base ++ "/Compiled.olean")
  let .defnInfo h ← findDecl compiled (ns ++ `sourceHash)
    | throw <| IO.userError "missing compiled hash"
  unless h.value == mkStrLit pin do throw <| IO.userError "stale compiled source hash"
  let cert ← if packed then pure compiled else readData (base ++ "/Certified.olean")
  let _ ← findDecl cert (ns ++ `certificate)
  let a ← if packed then pure compiled else readData (base ++ "/Article.olean")
  for k in ks.splitOn "," do
    let cn := ns ++ Name.mkSimple ("claim" ++ k)
    let mn := ns ++ Name.mkSimple ("meaningful" ++ k)
    let .thmInfo th ← findDecl cert (ns ++ Name.mkSimple ("verified" ++ k))
      | throw <| IO.userError s!"missing verified theorem {k}"
    unless th.type == mkAnd (mkConst mn) (mkConst cn) do
      throw <| IO.userError s!"wrong verified theorem type {k}"
    let ci ← findDecl a cn
    unless ci matches .defnInfo _ do throw <| IO.userError s!"missing claim {k}"
    emitDef ("claim:" ++ id) ci
  for name in defs.splitOn "|" do
    if name.isEmpty then continue
    let n := ns ++ Name.mkSimple name
    if let some ci := a.constants.find? (·.name == n) then
      emitDef ("def:" ++ id) ci
  emit #["ok", id]

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected one batch manifest"
  for line in ((← IO.FS.readFile file).replace "\r\n" "\n").splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | ["model", path] =>
      let a ← readData path
      for ci in a.constants do
        if ci.name.getRoot == `Leanify || ci.name.getRoot == `_private then
          emitDef "model" ci
    | [id, ns, pin, ks, defs, base] =>
      try article id ns pin ks defs base
      catch e => emit #["skip", id, e.toString]
    | _ => throw <| IO.userError "invalid manifest line"
