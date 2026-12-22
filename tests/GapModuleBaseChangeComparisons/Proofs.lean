import GapModuleBaseChangeComparisons.Article

namespace GapModuleBaseChangeComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,g,h,M⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,g,h,M⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,g,h,i,M⟩
  have := i.down
  have : IsOpenImmersion g := h.down ▸ i.down
  exact Iso.hom_inv_id _⟩

end GapModuleBaseChangeComparisons.Proofs
