import GapDependentPairLaws.Article

namespace GapDependentPairLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact ConstantIndexEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact NestedIndexEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact IndependentIndexEquiv.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact DistributeIndexEquiv.symm_apply_apply x⟩

end GapDependentPairLaws.Proofs
