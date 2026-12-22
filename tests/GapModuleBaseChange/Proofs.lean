import GapModuleBaseChange.Article

namespace GapModuleBaseChange.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ D x _
  let d := x.1
  let _ := d.2.2.1.val
  let _ := d.2.2.1.property
  apply congrArg (fun e : Module.End A d.2.1 => (⟨d,e⟩ : ScalarTargetEnd R A))
  apply d.2.2.2.property.algHom_ext
  intro v
  exact (d.2.2.2.property.endHom_comp_apply x.2 v).trans (d.2.2.2.property.lift_eq (d.2.2.2.val.comp x.2) v).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ D x _
  let d := x.1
  let _ := d.2.2.1.val
  let _ := d.2.2.1.property
  intro hz
  exact (congrArg d.2.2.2.property.toDual hz).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ D x _
  let d := x.1
  let _ := d.2.2.1.val
  let _ := d.2.2.1.property
  exact congrArg (Sigma.mk d) (d.2.2.2.property.equiv.apply_symm_apply x.2)⟩

end GapModuleBaseChange.Proofs
