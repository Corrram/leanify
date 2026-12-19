import GapIntegerUnitComparisons.Article

namespace GapIntegerUnitComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨h⟩,U,x⟩
  exact (Set.unitEquivUnitsInteger U K).symm_apply_apply x⟩

end GapIntegerUnitComparisons.Proofs
