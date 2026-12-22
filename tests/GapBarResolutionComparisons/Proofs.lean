import GapBarResolutionComparisons.Article

namespace GapBarResolutionComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact BarChainGroupEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact InhomogeneousChainGroupEquiv.symm_apply_apply x⟩

end GapBarResolutionComparisons.Proofs
