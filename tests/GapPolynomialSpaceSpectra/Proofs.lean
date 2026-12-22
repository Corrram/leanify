import GapPolynomialSpaceSpectra.Article

namespace GapPolynomialSpaceSpectra.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,S,h⟩
  have := h.down
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,R⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I,R,S,f⟩
  exact Iso.hom_inv_id _⟩

end GapPolynomialSpaceSpectra.Proofs
