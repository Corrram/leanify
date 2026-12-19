import GapCuspFormPresentations.Article

namespace GapCuspFormPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,x⟩
  exact (CuspForm.discriminantEquiv (k := k)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,x⟩
  exact (ModularForm.CuspForm.equivCuspFormSubmodule (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,x,y⟩
  exact map_add CuspForm.toModularFormₗ x y⟩

end GapCuspFormPresentations.Proofs
