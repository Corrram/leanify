import GapRationalClosedPoints.Article

namespace GapRationalClosedPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,h,X,f,l,x,c⟩
  let := k
  have := h.down
  have := l.down
  exact pointOfClosedPoint_comp f x c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,h,X,f,l,x,c⟩
  exact Iso.hom_inv_id _⟩

end GapRationalClosedPoints.Proofs
