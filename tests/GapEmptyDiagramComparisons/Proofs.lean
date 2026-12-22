import GapEmptyDiagramComparisons.Article

namespace GapEmptyDiagramComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,s,x⟩
  exact (isLimitEquivIsTerminalOfIsEmpty C s).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,X,x⟩
  exact (isTerminalEquivUnique F X).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,F,s,x⟩
  exact (isColimitEquivIsInitialOfIsEmpty C s).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,F,X,x⟩
  exact (isInitialEquivUnique F X).apply_symm_apply x⟩

end GapEmptyDiagramComparisons.Proofs
