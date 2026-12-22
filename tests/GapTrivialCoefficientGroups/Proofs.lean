import GapTrivialCoefficientGroups.Article

namespace GapTrivialCoefficientGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact TrivialOneCycleEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact TrivialOneCocycleEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact TrivialFirstCohomologyEquiv.symm_apply_apply x⟩

end GapTrivialCoefficientGroups.Proofs
