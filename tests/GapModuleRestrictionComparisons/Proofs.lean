import GapModuleRestrictionComparisons.Article

namespace GapModuleRestrictionComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h,M⟩
  have := h.down
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h,M⟩
  have := h.down
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,h,x,M⟩
  have := h.down
  exact Iso.hom_inv_id _⟩

end GapModuleRestrictionComparisons.Proofs
