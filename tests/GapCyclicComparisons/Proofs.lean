import GapCyclicComparisons.Article

namespace GapCyclicComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact groupHomologyCyclicEvenEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact groupHomologyCyclicOddEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact groupCohomologyCyclicEvenEquiv.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact groupCohomologyCyclicOddEquiv.symm_apply_apply x⟩

end GapCyclicComparisons.Proofs
