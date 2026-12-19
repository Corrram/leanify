import GapEmptyConeMapComparisons.Article

namespace GapEmptyConeMapComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,G,X,x⟩
  exact (isLimitMapConeEmptyConeEquiv G X).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,G,X,x⟩
  exact (isColimitMapCoconeEmptyCoconeEquiv G X).apply_symm_apply x⟩

end GapEmptyConeMapComparisons.Proofs
