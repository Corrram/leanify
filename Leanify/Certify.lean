import Leanify.Readable

/-! # Certifying an article

`#leanify_certify Foo "article.tex" using J` collects the justifications in
namespace `J`: `J.definedI : Foo.wellDefinedI` for every definition,
`J.proofK : Foo.obligationK` for the claims to verify and
`J.refuteK : Foo.meaningfulK ∧ ¬ Foo.claimK` for claims shown false. It then

* drops the proofs that use `sorry` (their claims stay unverified, so that an
  article can be certified while its proofs are being written), and the
  proofs of claims that cite a claim which is not verified;
* ranks the verified claims by their premises;
* audits each claim that the text derives (a proof sentence, or a statement
  closed by a compiled proof): its justification may use only Lean's and
  Mathlib's libraries, Leanify, the compiled article and helpers that are
  themselves audited, and never the justification of a claim that is not among
  its premises, so a proof sentence cannot be justified by a result that neither it
  nor an earlier sentence of its proof cites;
* takes `J.companionK : Foo.obligationK` instead of `J.proofK` as the justification of a
  claim that the text derives when the derivation is not the one of the text (a step that
  rests on sentences which are not read, proved from a formalization of the result): the
  claim is then reported as justified by a companion proof, and it is not audited;
* tries the standard tactic `leanify_step` on the obligation of each such claim
  and records whether it closes it (`set_option leanify.steps false` skips this):
  a step that needs a Lean argument beyond it is larger than it looks in the text;
* records, for each statement with hypotheses, whether `J.satisfiedK :
  Foo.satisfiableK` shows that they can hold together: a statement whose
  hypotheses cannot all hold is true for an empty reason;
* takes the statements that the article quotes from the literature without a proof
  (`Doc.quotedClaims`) as its assumptions: the axiom `Foo.Quoted.claimK` stands for the
  proof of each, the certificate may depend on these axioms and on no other beside the
  standard three, and the report says which verified claims rest on which of them;
* takes a definition without a proof that it is well defined (`J.definedI` missing, or
  with `sorry`) as assumed to be: the axiom `Foo.Assumed.wellDefinedI` stands for the proof,
  and the reports name these definitions;
* has the kernel check `Foo.certificate : Certificate Foo.model Foo.doc Foo.G …` and
  derives `Foo.verifiedK : Foo.meaningfulK ∧ Foo.claimK` from it;
* writes `<article>.leanify.md`, the report for a human reader (what is verified, what is
  assumed, result by result), `<article>.leanify.json`, the per-sentence status for readers and
  editors, and `<article>.leanify.tex`, the status of every labelled result for
  the margin marks of `leanify.sty`. -/
namespace Leanify
open Lean Elab Command Meta

/-- Module roots whose results any justification may use. -/
def permittedRoots : List Name :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
    `ImportGraph, `LeanSearchClient, `Leanify]

/-- Constants that `c` may not use: those from modules outside the permitted ones, and
the `forbidden` ones (the justifications of claims that `c`'s claim does not cite),
following helpers defined in the justification modules. -/
partial def auditConst (env : Environment) (permitted isLocal : Name → Bool) (c : Name)
    (forbidden : Name → Bool := fun _ => false) :
    StateM (NameSet × Array (Name × Name)) Unit := do
  if (← get).1.contains c then return
  modify fun (s, b) => (s.insert c, b)
  if forbidden c then
    modify fun (s, b) => (s, b.push (c, (moduleOf env c).getD .anonymous))
    return
  match moduleOf env c with
  | some m =>
    if permitted m then return
    if !isLocal m then
      modify fun (s, b) => (s, b.push (c, m))
      return
  | none => pure ()
  match env.find? c with
  | some ci => for d in ci.getUsedConstantsAsSet do auditConst env permitted isLocal d forbidden
  | none => pure ()

/-- `(∀ j ∈ premisesOf d k, holds d G j) → holds d G k`, as stated in `Certificate`. -/
def stepType (mE docE gE : Expr) (k : Nat) : MetaM Expr := do
  let pre := mkApp2 (Lean.mkConst ``Doc.premisesOf) docE (mkNatLit k)
  let hyp ← withLocalDeclD `j (Lean.mkConst ``Nat) fun j => do
    let body ← mkArrow (← mkAppM ``Membership.mem #[pre, j]) (mkApp4 (Lean.mkConst ``Doc.holds) mE docE gE j)
    mkForallFVars #[j] body
  mkArrow hyp (mkApp4 (Lean.mkConst ``Doc.holds) mE docE gE (mkNatLit k))

register_option leanify.steps : Bool := {
  defValue := true
  descr := "try the standard tactic leanify_step on every claim the text derives" }

/-- Does the standard tactic prove the proposition `ty` (an obligation)? What the
attempt logs is dropped: a failure of it is a result, not an error of the build. -/
def standardStep (ty : Expr) : CommandElabM Bool := do
  liftTermElabM do
    let saved ← Core.getAndEmptyMessageLog
    -- (a step that runs out of its budget is not standard: the exception of the limit is
    -- caught like any other)
    let ok ← tryCatchRuntimeEx
        (Term.withoutErrToSorry <|
          withTheReader Core.Context (fun c => { c with maxHeartbeats := 400000 * 1000 }) <| withCurrHeartbeats do
            let e ← Term.elabTermEnsuringType (← `(by leanify_step)) (some ty)
            Term.synthesizeSyntheticMVarsNoPostponing
            let e ← instantiateMVars e
            pure (!e.hasMVar && !e.hasSyntheticSorry && !e.hasSorry && !(← Core.getMessageLog).hasErrors))
        (fun _ => pure false)
    Core.setMessageLog saved
    pure ok

syntax (name := leanifyCertify) "#leanify_certify " ident str " using " ident : command

@[command_elab leanifyCertify] def elabLeanifyCertify : CommandElab := fun stx => do
  let ns := stx[1].getId
  let some rel := stx[2].isStrLit? | throwUnsupportedSyntax
  let jn := stx[4].getId
  checkFresh ns rel
  let d ← nativeDoc ns rel
  let env ← getEnv
  let nm (s : String) : Name := Name.mkSimple s
  -- justifications
  let usesSorry (n : Name) : CommandElabM Bool := do
    pure ((← liftCoreM <| Lean.collectAxioms n).contains ``sorryAx)
  -- a definition without a proof that it is well defined (none, or one with `sorry`) is
  -- assumed to be: the axiom `Foo.Assumed.wellDefinedI` stands for the proof, so that an
  -- article can be certified while these proofs are being written. The certificate then
  -- holds given these assumptions, which the reports name
  let mut defined : Array Name := #[]
  let mut assumedDefs : Array Nat := #[]
  for i in [0:d.values.length] do
    let n := jn ++ nm s!"defined{i}"
    let proved ← match env.find? n with
      | some ci =>
        unless ci.type == Lean.mkConst (ns ++ nm s!"wellDefined{i}") do
          throwError "{n} must have type {ns ++ nm s!"wellDefined{i}"}"
        pure !(← usesSorry n)
      | none => pure false
    if proved then defined := defined.push n
    else
      let ax := ns ++ `Assumed ++ nm s!"wellDefined{i}"
      liftCoreM <| addDecl <| Declaration.axiomDecl
        { name := ax, levelParams := [], type := Lean.mkConst (ns ++ nm s!"wellDefined{i}"), isUnsafe := false }
      defined := defined.push ax
      assumedDefs := assumedDefs.push i
  unless assumedDefs.isEmpty do
    let shown := String.intercalate ", " (assumedDefs.toList.map fun i => s!"{i} ({defName d i})")
    logInfo m!"{assumedDefs.size} definitions are assumed to be well defined ({jn}.definedI is missing or uses sorry): {shown}"
  -- a statement that the article quotes from the literature and does not prove is an
  -- assumption: the axiom `Foo.Quoted.claimK` of `#leanify_semantics` stands for its
  -- proof, unless the justifications prove it after all
  let quotedAxiom (k : Nat) : Option Name :=
    let n := ns ++ `Quoted ++ nm s!"claim{k}"
    if d.quotedClaims.contains k && env.contains n then some n else none
  let mut justified : Array (Option Name) := #[]
  let mut notes : Array String := Array.replicate d.claims.length ""
  -- (a claim that the text derives and that `J.companionK` justifies is justified by a
  -- companion proof: it is not audited against its citations, and it is reported so)
  let mut byCompanion : Array Bool := Array.replicate d.claims.length false
  for k in [0:d.claims.length] do
    let nProof := jn ++ nm s!"proof{k}"
    let nComp := jn ++ nm s!"companion{k}"
    if env.contains nProof && env.contains nComp then
      throwError "{nProof} and {nComp}: give claim {k} one justification"
    let n := if env.contains nProof then nProof else nComp
    if !env.contains nProof && env.contains nComp then byCompanion := byCompanion.set! k true
    match env.find? n with
    | some ci =>
      unless ci.type == Lean.mkConst (ns ++ nm s!"obligation{k}") do
        throwError "{n} must have type {ns ++ nm s!"obligation{k}"}"
      if ← usesSorry n then
        match quotedAxiom k with
        | some ax => justified := justified.push (some ax)
        | none =>
          notes := notes.set! k s!"its proof {n} uses sorry"
          justified := justified.push none
      else justified := justified.push (some n)
    | none => justified := justified.push (quotedAxiom k)
  let isQuoted (js : Array (Option Name)) (k : Nat) : Bool :=
    (quotedAxiom k).isSome && js[k]! == quotedAxiom k
  -- refutations: the claim is meaningful and false
  let mut refuted : Array (Option Name) := #[]
  for k in [0:d.claims.length] do
    let n := jn ++ nm s!"refute{k}"
    match env.find? n with
    | some ci =>
      let expected := mkAnd (Lean.mkConst (ns ++ nm s!"meaningful{k}")) (mkNot (Lean.mkConst (ns ++ nm s!"claim{k}")))
      unless ← liftTermElabM (Meta.isDefEq ci.type expected) do
        throwError "{n} must have type {ns ++ nm s!"meaningful{k}"} ∧ ¬ {ns ++ nm s!"claim{k}"}"
      if ← usesSorry n then
        notes := notes.set! k s!"its refutation {n} uses sorry"
        refuted := refuted.push none
      else
        let thm := ns ++ nm s!"refuted{k}"
        liftCoreM <| addDecl <| Declaration.thmDecl
          { name := thm, levelParams := [], type := expected, value := Lean.mkConst n }
        refuted := refuted.push (some thm)
        -- a proof of a refuted claim can only rest on false premises: it does not count
        justified := justified.set! k none
    | none => refuted := refuted.push none
  -- verified claims are closed under premises: a proof of a claim that cites an
  -- unverified one does not count
  let mut dropped := true
  while dropped do
    dropped := false
    for k in [0:d.claims.length] do
      if justified[k]!.isNone then continue
      if let some j := d.claims[k]!.premises.find? (justified[·]!.isNone) then
        justified := justified.set! k none
        notes := notes.set! k s!"it rests on claim {j}, which is {if refuted[j]!.isSome then "refuted" else "not verified"}"
        dropped := true
  for k in [0:d.claims.length] do
    if !notes[k]!.isEmpty then logInfo m!"claim {k} is not verified: {notes[k]!}"
    if refuted[k]!.isSome then logInfo m!"claim {k} is false: {refuted[k]!.get!}"
  -- ranks: the longest chain of premises below a claim (the premise graph must be acyclic)
  let mut rank : Array Nat := Array.replicate d.claims.length 0
  let mut changed := true
  let mut rounds := 0
  while changed do
    changed := false
    rounds := rounds + 1
    if rounds > d.claims.length + 1 then throwError "the premises of the claims form a cycle"
    for k in [0:d.claims.length] do
      let r := d.claims[k]!.premises.foldl (fun m j => max m (rank[j]! + 1)) 0
      if r != rank[k]! then
        rank := rank.set! k r
        changed := true
  let verified := (List.range d.claims.length).filter fun k => justified[k]!.isSome
  -- audit of claims derived in the text
  -- the compiled article, and the modules of its vocabulary and model
  let vocabMod := match env.find? (ns ++ `vocab) with
    | some (.defnInfo v) => v.value.getAppFn.constName?.bind (moduleOf env)
    | _ => none
  let modelMod := match env.find? (ns ++ `model) with
    | some (.defnInfo v) => v.value.getAppFn.constName?.bind (moduleOf env)
    | _ => none
  let articleMods := [moduleOf env (ns ++ `doc), moduleOf env (ns ++ `claim0), vocabMod, modelMod].filterMap id
  let localMods := (justified.toList.filterMap id ++ defined.toList).filterMap (moduleOf env)
  let permitted (m : Name) : Bool := articleMods.contains m || permittedRoots.any (·.isPrefixOf m)
  let isLocal (m : Name) : Bool := localMods.contains m
  let fromText (k : Nat) : Bool :=
    !byCompanion[k]! &&
    match d.claims[k]!.role with
    | .step _ => true
    | _ => !d.claims[k]!.premises.isEmpty
  for k in verified do
    if fromText k && !isQuoted justified k then
      let some n := justified[k]! | continue
      -- the justifications of the other claims: a premise is a hypothesis of the
      -- obligation, and a claim that is not a premise is not cited
      let premises := d.claims[k]!.premises
      let others : List (Name × Nat) := (List.range d.claims.length).flatMap fun j =>
        if j == k || premises.contains j then []
        else [(jn ++ nm s!"proof{j}", j), (jn ++ nm s!"companion{j}", j), (jn ++ nm s!"refute{j}", j),
          (ns ++ `Quoted ++ nm s!"claim{j}", j)]
      let (_, (_, bad)) := (auditConst env permitted isLocal n (fun c => others.any (·.1 == c))).run ({}, #[])
      let uncited := (bad.toList.filterMap fun (c, _) => others.lookup c).eraseDups
      unless uncited.isEmpty do
        let shown := String.intercalate ", " (uncited.take 5 |>.map fun j => s!"claim {j}")
        throwError "claim {k} is derived in the text from its citations, but its justification {n} uses \
          the justification of {shown}, which neither its sentence nor an earlier one of its proof cites: cite it in the text"
      unless bad.isEmpty do
        let shown := bad.toList.take 5 |>.map fun (c, m) => s!"{c} (from {m})"
        throwError "claim {k} is derived in the text from its citations, but its justification {n} uses {shown}"
  -- the size of the steps: does the standard tactic close each claim the text derives?
  let mut steps : Array String := Array.replicate d.claims.length ""
  if leanify.steps.get (← getOptions) then
    for k in verified do
      if fromText k && !isQuoted justified k then
        let ok ← standardStep (Lean.mkConst (ns ++ nm s!"obligation{k}"))
        steps := steps.set! k (if ok then "standard" else "argument")
  -- the hypotheses of the claims: are they shown to hold together? (`satisfiedK`, for the
  -- first claim `K` made under them)
  let mut shownAt : Array Bool := Array.replicate d.claims.length false
  for k in [0:d.claims.length] do
    if d.hypsOf k == some k then
      let prop := ns ++ nm s!"satisfiable{k}"
      let n := jn ++ nm s!"satisfied{k}"
      let shown ← match env.find? n with
        | some ci =>
          unless ci.type == Lean.mkConst prop do throwError "{n} must have type {prop}"
          -- (shown: proved without `sorry` and from the standard axioms alone)
          let axioms ← liftCoreM <| Lean.collectAxioms n
          pure (axioms.all fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
        | none => pure false
      shownAt := shownAt.set! k shown
  let hyps : Array String := (Array.range d.claims.length).map fun k => match d.hypsOf k with
    | some j => if shownAt[j]! then "shown" else "open"
    | none => ""
  -- the certificate
  let natE := Lean.mkConst ``Nat
  let listNat (xs : List Nat) : Expr := listExpr natE (xs.map mkNatLit)
  let ranks := (List.range d.claims.length).map fun k => rank[k]!
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name := ns ++ `verifiedClaims, levelParams := [], type := mkApp (Lean.mkConst ``List [Level.zero]) natE,
      value := listNat verified, hints := .abbrev, safety := .safe }
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name := ns ++ `claimRanks, levelParams := [], type := mkApp (Lean.mkConst ``List [Level.zero]) natE,
      value := listNat ranks, hints := .abbrev, safety := .safe }
  let docE := Lean.mkConst (ns ++ `doc)
  let gE := Lean.mkConst (ns ++ `G)
  let mE := Lean.mkConst (ns ++ `model)
  let verE := Lean.mkConst (ns ++ `verifiedClaims)
  let rankE := Lean.mkConst (ns ++ `claimRanks)
  kernelRefl (ns ++ `rankedOk) (Lean.mkConst ``Bool) (mkApp3 (Lean.mkConst ``Doc.ranked) docE verE rankE)
    (Lean.mkConst ``Bool.true)
  let conj (ps : List (Expr × Expr)) : Expr :=
    ps.foldr (fun (ty, pf) (accTy, accPf) =>
      (mkAnd ty accTy, mkApp4 (Lean.mkConst ``And.intro) ty accTy pf accPf))
      (Lean.mkConst ``True, Lean.mkConst ``True.intro) |>.2
  let welldefTy (i : Nat) : Expr := mkApp4 (Lean.mkConst ``Doc.welldef) mE docE gE (mkNatLit i)
  let holdsTy (k : Nat) : Expr := mkApp4 (Lean.mkConst ``Doc.holds) mE docE gE (mkNatLit k)
  let defsPfs := (List.range d.values.length).map fun i =>
    (welldefTy i, mkApp4 (Lean.mkConst ``Eq.mpr [Level.zero]) (welldefTy i)
      (Lean.mkConst (ns ++ nm s!"wellDefined{i}")) (Lean.mkConst (ns ++ nm s!"welldef{i}"))
      (Lean.mkConst defined[i]!))
  let mut stepPfs : List (Expr × Expr) := []
  for k in verified do
    let ty ← liftTermElabM <| stepType mE docE gE k
    stepPfs := stepPfs ++ [(ty, mkApp (Lean.mkConst (ns ++ nm s!"obligation{k}_sound"))
      (Lean.mkConst justified[k]!.get!))]
  let certTy := mkApp5 (Lean.mkConst ``Certificate) mE docE gE verE rankE
  let certPf := mkAppN (Lean.mkConst ``Certificate.ofLists)
    #[mE, docE, gE, verE, rankE, mkNatLit d.values.length, Lean.mkConst (ns ++ `definitionCount),
      Lean.mkConst (ns ++ `env), conj defsPfs, Lean.mkConst (ns ++ `rankedOk), conj stepPfs]
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := ns ++ `certificate, levelParams := [], type := certTy, value := certPf }
  -- every verified claim, as its readable statement
  for k in verified do
    let readable := mkAnd (Lean.mkConst (ns ++ nm s!"meaningful{k}")) (Lean.mkConst (ns ++ nm s!"claim{k}"))
    let mem ← liftTermElabM do
      let e ← mkAppM ``List.elem #[mkNatLit k, verE]
      let rfl ← mkEqRefl (Lean.mkConst ``Bool.true)
      mkAppOptM ``List.mem_of_elem_eq_true #[none, none, none, mkNatLit k, verE,
        some (← mkExpectedTypeHint rfl (← mkEq e (Lean.mkConst ``Bool.true)))]
    let sound := mkAppN (Lean.mkConst ``Certificate.sound) #[mE, docE, gE, verE, rankE,
      Lean.mkConst (ns ++ `certificate), mkNatLit k, mem]
    let pf := mkApp4 (Lean.mkConst ``Eq.mp [Level.zero]) (holdsTy k) readable
      (Lean.mkConst (ns ++ nm s!"holds{k}")) sound
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := ns ++ nm s!"verified{k}", levelParams := [], type := readable, value := pf }
  -- axioms
  let axs ← liftCoreM <| Lean.collectAxioms (ns ++ `certificate)
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  -- (the statements quoted from the literature are the assumptions of the article: they
  -- are axioms of the certificate, and the only ones beside the standard three)
  let quotedAxioms := (List.range d.claims.length).filterMap fun k =>
    if isQuoted justified k then quotedAxiom k else none
  let assumedAxioms := assumedDefs.toList.map fun i => ns ++ `Assumed ++ nm s!"wellDefined{i}"
  let extra := axs.toList.filter fun a =>
    !standard.contains a && !quotedAxioms.contains a && !assumedAxioms.contains a
  unless extra.isEmpty do throwError "the certificate depends on nonstandard axioms {extra}"
  for r in refuted.toList.filterMap id do
    let extra := (← liftCoreM <| Lean.collectAxioms r).toList.filter (!standard.contains ·)
    unless extra.isEmpty do throwError "the refutation {r} depends on nonstandard axioms {extra}"
  -- the quoted statements that each verified claim rests on: its own, and those of its premises
  let mut rests : Array (List Nat) := Array.replicate d.claims.length []
  for k in (verified.toArray.qsort fun a b => rank[a]! < rank[b]!) do
    let own := if isQuoted justified k then [k] else []
    rests := rests.set! k (own ++ d.claims[k]!.premises.flatMap fun j => rests[j]!).eraseDups
  -- report
  let status (k : Nat) : String :=
    if refuted[k]!.isSome then "refuted"
    else if justified[k]!.isNone then "unverified"
    else if isQuoted justified k then "quoted" else if fromText k then "text" else "companion"
  let refutation (k : Nat) : Option Name := refuted[k]!.map fun _ => jn ++ nm s!"refute{k}"
  let infos : Array ClaimInfo := (List.range d.claims.length).toArray.map fun k =>
    { status := status k, rank := rank[k]!, step := steps[k]!, hypotheses := hyps[k]!,
      rests := if isQuoted justified k then [] else rests[k]!,
      justification := ((justified[k]!.orElse fun _ => refutation k).map toString).getD "",
      module := (((justified[k]!.orElse fun _ => refutation k).bind (moduleOf env)).map toString).getD "",
      note := notes[k]! }
  let defInfos := defined.map fun n => (toString n, ((moduleOf env n).map toString).getD "")
  -- (in the reports, the verified claims are those that are proved: not the quoted ones)
  writeReport ns jn rel d infos defInfos (verified.filter fun k => !isQuoted justified k) axs.toList
  let count (st : String) := ((List.range d.claims.length).filter (status · == st)).length
  let standard := (steps.toList.filter (· == "standard")).length
  let tried := (steps.toList.filter (· != "")).length
  if tried > 0 then
    logInfo m!"of the {tried} claims derived in the text, the standard tactic closes {standard}"
  let reps := (List.range d.claims.length).filter fun k => d.hypsOf k == some k
  unless reps.isEmpty do
    logInfo m!"claims are made under {reps.length} set{if reps.length == 1 then "" else "s"} of hypotheses; {(reps.filter (shownAt[·]!)).length} \
      of them are shown to hold together ({jn}.satisfiedK)"
  let quoted := count "quoted"
  let resting := ((List.range d.claims.length).filter fun k => status k != "quoted" && !rests[k]!.isEmpty).length
  let quotedText := if quoted == 0 then "" else
    s!" {quoted} quoted from the literature and assumed ({resting} of the verified claims rest on them),"
  -- the verified claims that follow a sentence of their result or proof that is not read
  let after := (d.openContext.filter fun (k, _) => status k == "text" || status k == "companion").length
  let afterText := if after == 0 then "" else
    s!" ({after} of the verified claims follow a sentence of their result or proof that is not read: they are verified as read)"
  logInfo m!"{d.claims.length} claims: {count "text"} derived in the text from their citations, \
    {count "companion"} justified by companion proofs,{quotedText} {count "refuted"} refuted, \
    {count "unverified"} unverified{afterText}; {d.values.length - assumedDefs.size} definitions well defined\
    {if assumedDefs.isEmpty then "" else s!", {assumedDefs.size} assumed to be"}. Axioms: {axs.toList}"

end Leanify
