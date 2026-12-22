import GapPrincipalLocalizationTensors.Article

namespace GapPrincipalLocalizationTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,x,z⟩
  exact (IsLocalization.Away.tensorEquiv S x (Localization.Away x)).apply_symm_apply z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,x,z⟩
  let _ : Algebra S (TensorProduct R (Localization.Away x) S) := Algebra.TensorProduct.rightAlgebra
  exact (IsLocalization.Away.tensorRightEquiv S x (Localization.Away x)).apply_symm_apply z⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,x,z⟩
  exact (IsLocalization.Away.tensorProductEquivTMulRight R S x (Localization.Away x)).symm_apply_apply z⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,x,z⟩
  exact (Localization.awayEquivAdjoin x).symm_apply_apply z⟩

end GapPrincipalLocalizationTensors.Proofs
