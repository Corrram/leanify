import GapAffineArrowDuality.Article

namespace GapAffineArrowDuality.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,h,k,f⟩
  have := h.down
  have := k.down
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,f,p⟩
  exact Iso.hom_inv_id _⟩

end GapAffineArrowDuality.Proofs
