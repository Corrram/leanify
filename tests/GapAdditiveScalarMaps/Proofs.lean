import GapAdditiveScalarMaps.Article

namespace GapAdditiveScalarMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ f
  exact (multiplesHom M).apply_symm_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ f
  exact (addMonoidHomLequivNat (A := ℕ) (B := M) ℕ).apply_symm_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ f
  change (addMonoidHomLequivNat (A := ℕ) (B := M) ℕ) (multiplesHom M ((multiplesHom M).symm ((addMonoidHomLequivNat (A := ℕ) (B := M) ℕ).symm f))) = f
  rw [Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ f
  exact (addMonoidHomLequivInt (A := ℤ) (B := M) ℤ).apply_symm_apply f⟩

end GapAdditiveScalarMaps.Proofs
