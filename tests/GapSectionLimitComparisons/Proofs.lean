import GapSectionLimitComparisons.Article

namespace GapSectionLimitComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,a,h,x⟩
  exact (Types.isLimitEquivSections h).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,x⟩
  exact (Types.sectionsEquiv.{0} F).symm_apply_apply x⟩

end GapSectionLimitComparisons.Proofs
