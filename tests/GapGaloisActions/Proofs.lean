import GapGaloisActions.Article

namespace GapGaloisActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ d x _
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2.1
  let _ := x.1.2.property.2.2
  apply congrArg (Sigma.mk x.1)
  exact (IsGaloisGroup.intermediateFieldEquivSubgroup_symm_apply x.1.1 K L (H := (IsGaloisGroup.intermediateFieldEquivSubgroup x.1.1 K L) x.2)).symm.trans ((IsGaloisGroup.intermediateFieldEquivSubgroup x.1.1 K L).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ d x _
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2.1
  let _ := x.1.2.property.2.2
  apply congrArg (Sigma.mk x.1)
  have he := (IsGaloisGroup.intermediateFieldEquivSubgroup x.1.1 K L).apply_symm_apply (OrderDual.toDual x.2)
  rw [IsGaloisGroup.intermediateFieldEquivSubgroup_symm_apply] at he
  exact congrArg OrderDual.ofDual he⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ d x _ h
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2.1
  let _ := x.1.2.property.2.2
  change x.2 = ⊤ at h
  change (FixedPoints.intermediateField x.2 : IntermediateField K L) = ⊥
  rw [h, IsGaloisGroup.fixedPoints_top]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ L _ _ d a
  let _ := d.2.val
  let _ := d.2.property.2.2
  exact (IsGaloisGroup.ringEquivFixedPoints d.1 K L).symm_apply_apply a⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro K _ L _ _ d
  exact map_one (algebraMap K L)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro K _ L _ _ d x _
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2.1
  let _ := x.1.2.property.2.2
  exact congrArg (Sigma.mk x.1) ((IsGaloisGroup.mulEquivAlgEquiv x.1.1 K L).symm_apply_apply x.2)⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro K _ L _ _ d y x _
  let _ := x.1.2.val
  let _ := x.1.2.property.1
  let _ := x.1.2.property.2.1
  let _ := x.1.2.property.2.2
  let _ := y.2.val
  let _ := y.2.property.1
  let _ := y.2.property.2.2
  funext v
  exact IsGaloisGroup.mulEquivCongr_apply_smul x.1.1 y.1 K L x.2 v⟩

end GapGaloisActions.Proofs
