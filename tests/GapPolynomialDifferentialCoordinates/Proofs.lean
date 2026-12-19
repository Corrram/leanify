import GapPolynomialDifferentialCoordinates.Article

namespace GapPolynomialDifferentialCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,x⟩
  exact (KaehlerDifferential.polynomialEquiv R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,x⟩
  exact (KaehlerDifferential.mvPolynomialEquiv R I).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,x⟩
  exact ((KaehlerDifferential.mvPolynomialBasis R I).repr).symm_apply_apply x⟩

end GapPolynomialDifferentialCoordinates.Proofs
