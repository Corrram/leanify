import GapSchemeCoproductCovers.Article

namespace GapSchemeCoproductCovers.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,P,h,k,U,i⟩
  have := h.down
  have := k.down
  exact U.toSigma.w₀ i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,P,h,k,U,V,W,f,g⟩
  have := h.down
  have := k.down
  exact (Scheme.Cover.sigmaFunctor (S := S) (P := P)).map_comp f g⟩

end GapSchemeCoproductCovers.Proofs
