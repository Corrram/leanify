import GapAlgebraicallyIndependentCoordinates.Article

namespace GapAlgebraicallyIndependentCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,z,⟨h⟩,x⟩
  exact (AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin h).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,I,z,⟨h⟩,x⟩
  exact (AlgebraicIndependent.aevalEquivField h).symm_apply_apply x⟩

end GapAlgebraicallyIndependentCoordinates.Proofs
