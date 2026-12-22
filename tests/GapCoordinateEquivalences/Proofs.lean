import GapCoordinateEquivalences.Article

namespace GapCoordinateEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact JBOptionFinsuppSplitEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact JBSymOneEntryEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact JBCurriedArityEquiv.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact JBCurriedFamilyEquiv.symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro x
  exact JBQuotientClassSetEquiv.symm_apply_apply x⟩

end GapCoordinateEquivalences.Proofs
