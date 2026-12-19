import GapPermutationCycleRecoveries.Article

namespace GapPermutationCycleRecoveries.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,f,d,x⟩
  exact ((Equiv.Perm.isoCycle (α := A))).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,f,d,x⟩
  exact ((Equiv.Perm.isoCycle' (α := A))).symm_apply_apply x⟩

end GapPermutationCycleRecoveries.Proofs
