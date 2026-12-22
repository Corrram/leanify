import GapMappedMultiforkComparisons.Article

namespace GapMappedMultiforkComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,D,a,F,x⟩
  exact (Multifork.isLimitMapEquiv a F).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,D,a,F,x⟩
  exact (Multicofork.isColimitMapEquiv a F).apply_symm_apply x⟩

end GapMappedMultiforkComparisons.Proofs
