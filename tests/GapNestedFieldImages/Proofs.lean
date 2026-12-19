import GapNestedFieldImages.Article

namespace GapNestedFieldImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ b x _
  let d := x.1
  let _ := d.2.2.2.1
  let _ := d.2.2.2.2.val
  let _ := d.2.2.2.2.property
  exact congrArg (Sigma.mk d) ((d.2.1.extendRightEquiv' L d.2.2.1).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ b x _ h
  let d := x.1
  let _ := d.2.2.2.1
  let _ := d.2.2.2.2.val
  let _ := d.2.2.2.2.property
  exact (congrArg (d.2.1.extendRightEquiv' L d.2.2.1).symm h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ x h
  let _ := x.1.property
  exact (congrArg (IntermediateField.restrictRestrictAlgEquivMapHom K x.1.val x.2.1 L) h).trans (map_one _)⟩

end GapNestedFieldImages.Proofs
