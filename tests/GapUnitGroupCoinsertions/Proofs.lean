import GapUnitGroupCoinsertions.Article

namespace GapUnitGroupCoinsertions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.m
  exact congrArg (Sigma.mk D) (ofUnits_units_gci.choice_eq D.U D.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.m
  exact congrArg (Sigma.mk D) (ofAddUnits_addUnits_gci.choice_eq D.U D.h)⟩

end GapUnitGroupCoinsertions.Proofs
