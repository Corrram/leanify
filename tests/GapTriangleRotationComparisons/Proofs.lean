import GapTriangleRotationComparisons.Article

namespace GapTriangleRotationComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,T⟩
  exact ((rotateRotateRotateIso C).app T).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,T⟩
  exact ((invRotateInvRotateInvRotateIso C).app T).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,u,⟨d⟩,T⟩
  exact ((invRotateIsoRotateRotateShiftFunctorNegOne C).app T).hom_inv_id⟩

end GapTriangleRotationComparisons.Proofs
