import GapNormalizationComparisons.Article

namespace GapNormalizationComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h,k,S,g⟩
  have := h.down
  have := k.down
  exact f.normalizationPullback_snd g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h,k,S,a,b,i,e⟩
  have := h.down
  have := k.down
  have := i.down
  exact f.normalizationDesc_comp a b e.down⟩

end GapNormalizationComparisons.Proofs
