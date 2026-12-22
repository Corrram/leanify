import GapGroupDerivedComparisons.Article

namespace GapGroupDerivedComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact BarCohomologyComparisonEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact GroupTorComparisonEquiv.symm_apply_apply x⟩

end GapGroupDerivedComparisons.Proofs
