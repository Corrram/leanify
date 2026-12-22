import GapConeUniversalEquivalences.Article

namespace GapConeUniversalEquivalences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a,x⟩
  exact (a.isLimitEquivIsTerminal).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,a,x⟩
  exact (a.isColimitEquivIsInitial).symm_apply_apply x⟩

end GapConeUniversalEquivalences.Proofs
