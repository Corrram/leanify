import GapDiscreteCondensedSets.Article

namespace GapDiscreteCondensedSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact LightCondSetLCHomEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact LightCondSetDiscreteHomEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact CondensedSetLCHomEquiv.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact CondensedSetDiscreteHomEquiv.symm_apply_apply x⟩

end GapDiscreteCondensedSets.Proofs
