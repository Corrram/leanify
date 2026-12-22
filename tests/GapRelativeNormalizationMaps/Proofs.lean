import GapRelativeNormalizationMaps.Article

namespace GapRelativeNormalizationMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h,k⟩
  have := h.down
  have := k.down
  exact f.toNormalization_fromNormalization⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h,k,U⟩
  have := h.down
  have := k.down
  exact f.fromNormalization_preimage U⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,h,k,U⟩
  exact Iso.hom_inv_id _⟩

end GapRelativeNormalizationMaps.Proofs
