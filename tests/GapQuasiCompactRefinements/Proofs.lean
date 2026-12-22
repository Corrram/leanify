import GapQuasiCompactRefinements.Article

namespace GapQuasiCompactRefinements.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,U,h⟩
  have := h
  exact inferInstanceAs (QuasiCompactCover (QuasiCompactCover.ulift U))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,U,h,i⟩
  have := h.down
  exact (QuasiCompactCover.uliftHom U).w₀ i⟩

end GapQuasiCompactRefinements.Proofs
