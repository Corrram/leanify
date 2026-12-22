import GapShortComplexLimitComparisons.Article

namespace GapShortComplexLimitComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, b, J, j, F⟩
  intro h
  exact (CategoryTheory.ShortComplex.isLimitLimitCone F).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, b, J, j, F⟩
  intro h
  exact (CategoryTheory.ShortComplex.isLimitOfIsLimitπ (CategoryTheory.ShortComplex.limitCone F) (CategoryTheory.ShortComplex.isLimitπ₁MapConeLimitCone F) (CategoryTheory.ShortComplex.isLimitπ₂MapConeLimitCone F) (CategoryTheory.ShortComplex.isLimitπ₃MapConeLimitCone F)).lift_self⟩

end GapShortComplexLimitComparisons.Proofs
