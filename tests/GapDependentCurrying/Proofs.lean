import GapDependentCurrying.Article

namespace GapDependentCurrying.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact CurryFamilyEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact TagProofEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact UniverseTagEquiv.symm_apply_apply x⟩

end GapDependentCurrying.Proofs
