import GapFiniteCoordinateInsertion.Article

namespace GapFiniteCoordinateInsertion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact JBConsCoordinateEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact JBInsertCoordinateEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact JBNewOptionalPointEquiv.symm_apply_apply x⟩

end GapFiniteCoordinateInsertion.Proofs
