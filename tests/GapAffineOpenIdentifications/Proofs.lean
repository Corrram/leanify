import GapAffineOpenIdentifications.Article

namespace GapAffineOpenIdentifications.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,h⟩
  have := h.down
  exact Scheme.isoSpec_inv_toSpecΓ X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,h,U⟩
  have := h.down
  exact (IsOpenImmersion.affineOpensEquiv f).symm_apply_apply U⟩

end GapAffineOpenIdentifications.Proofs
