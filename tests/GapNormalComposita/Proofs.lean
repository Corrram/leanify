import GapNormalComposita.Article

namespace GapNormalComposita.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ d x
  let _ := d.2.2.property
  exact (d.2.2.val.liftNormal L).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ d h
  let _ := d.2.2.property.1
  let _ := d.2.2.property.2
  exact (congrArg (IntermediateField.restrictNormalHomSupProd d.1 d.2.1) h).trans (map_one _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ d h
  let _ := d.2.2.property.1
  let _ := d.2.2.property.2
  exact IntermediateField.restrictNormalHomSupProd_injective d.1 d.2.1 (h.trans (map_one (IntermediateField.restrictNormalHomSupProd d.1 d.2.1)).symm)⟩

end GapNormalComposita.Proofs
