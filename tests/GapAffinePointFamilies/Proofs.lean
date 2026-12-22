import GapAffinePointFamilies.Article

namespace GapAffinePointFamilies.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,x⟩
  exact U.property.fromSpecStalk_closedPoint x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,R,X,h⟩
  have := h.down
  exact pointsPi_surjective_of_isAffine R X⟩

end GapAffinePointFamilies.Proofs
