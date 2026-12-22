import GapOpenImmersionLifts.Article

namespace GapOpenImmersionLifts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,f,g,h,k⟩
  have := h.down
  exact IsOpenImmersion.lift_fac f g k.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,f,g,h,k,e⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,Z,f,g,h,x⟩
  exact Iso.hom_inv_id _⟩

end GapOpenImmersionLifts.Proofs
