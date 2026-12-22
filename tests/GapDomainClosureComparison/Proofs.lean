import GapDomainClosureComparison.Article

namespace GapDomainClosureComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ b x _
  let d := x.1
  let _ := d.ringS
  let _ := d.domS
  let _ := d.baseS
  let _ := d.freeS
  let _ := d.fieldL
  let _ := d.baseL
  let _ := d.overL
  let _ := d.tower
  let _ := d.freeL
  let _ := d.closureL
  let _ := d.algL
  let _ := d.fieldM
  let _ := d.baseM
  let _ := d.freeM
  let _ := d.closureM
  exact congrArg (Sigma.mk d) ((IsAlgClosure.equivOfAlgebraic' R d.S d.L d.M).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ b x _
  let d := x.1
  let _ := d.ringS
  let _ := d.domS
  let _ := d.baseS
  let _ := d.freeS
  let _ := d.fieldL
  let _ := d.baseL
  let _ := d.overL
  let _ := d.tower
  let _ := d.freeL
  let _ := d.closureL
  let _ := d.algL
  let _ := d.fieldM
  let _ := d.baseM
  let _ := d.freeM
  let _ := d.closureM
  exact congrArg (Sigma.mk d) ((IsAlgClosure.equivOfAlgebraic' R d.S d.L d.M).apply_symm_apply x.2)⟩

end GapDomainClosureComparison.Proofs
