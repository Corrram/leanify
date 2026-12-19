import GapPolynomialTensorCoordinates.Article

namespace GapPolynomialTensorCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, a, p⟩
  exact (PolyEquivTensor.equiv R A).apply_symm_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, a, s⟩
  exact PolynomialLaw.range_φ R s⟩

end GapPolynomialTensorCoordinates.Proofs
