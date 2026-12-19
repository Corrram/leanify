import GapModularTransferValues.Article

namespace GapModularTransferValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨N,⟨h⟩,k,f,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨N,⟨h⟩,k,f,z⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨N,⟨h⟩,k,f,z⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨N,⟨h⟩,k,f⟩
  exact ModularForm.norm_eq_zero_iff (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f⟩

end GapModularTransferValues.Proofs
