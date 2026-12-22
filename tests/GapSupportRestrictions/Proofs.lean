import GapSupportRestrictions.Article

namespace GapSupportRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact FiniteSupportRestrictionEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact SingletonSupportEvaluationEquiv.symm_apply_apply x⟩

end GapSupportRestrictions.Proofs
