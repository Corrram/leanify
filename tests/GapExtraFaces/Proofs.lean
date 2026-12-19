import GapExtraFaces.Article

namespace GapExtraFaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G, n⟩
  exact (classifyingSpaceUniversalCover.extraDegeneracyAugmentedCechNerve G).s_comp_δ₀ n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G, n⟩
  exact (classifyingSpaceUniversalCover.extraDegeneracyCompForgetAugmented G).s_comp_δ₀ n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, n⟩
  exact (classifyingSpaceUniversalCover.extraDegeneracyCompForgetAugmentedToModule R G).s_comp_δ₀ n⟩

end GapExtraFaces.Proofs
