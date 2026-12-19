import GapModuleRestrictionLaws.Article

namespace GapModuleRestrictionLaws.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h⟩
  have := h.down
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,M⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,h,Z,g,k,M⟩
  have := h.down
  have := k.down
  exact Iso.hom_inv_id _⟩

end GapModuleRestrictionLaws.Proofs
