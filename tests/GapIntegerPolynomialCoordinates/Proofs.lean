import GapIntegerPolynomialCoordinates.Article

namespace GapIntegerPolynomialCoordinates.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,X,v⟩
  exact (AffineSpace.toSpecMvPolyIntEquiv I (X := X)).apply_symm_apply v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,X,f⟩
  exact (AffineSpace.toSpecMvPolyIntEquiv I (X := X)).symm_apply_apply f⟩

end GapIntegerPolynomialCoordinates.Proofs
