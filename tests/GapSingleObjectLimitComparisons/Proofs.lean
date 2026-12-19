import GapSingleObjectLimitComparisons.Article

namespace GapSingleObjectLimitComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,F,x⟩
  exact (CategoryTheory.Limits.SingleObj.Types.limitEquivFixedPoints F).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,F,x⟩
  exact (CategoryTheory.Limits.SingleObj.Types.colimitEquivQuotient F).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,F,x⟩
  exact (CategoryTheory.Limits.SingleObj.colimitTypeRelEquivOrbitRelQuotient F).symm_apply_apply x⟩

end GapSingleObjectLimitComparisons.Proofs
