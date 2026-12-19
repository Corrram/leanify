import GapHahnArchimedeanClasses.Article

namespace GapHahnArchimedeanClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x
  exact (HahnSeries.finiteArchimedeanClassOrderIsoLex ℤ ℚ).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x
  exact (HahnSeries.finiteArchimedeanClassOrderIso ℤ ℚ).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro x
  exact (HahnSeries.archimedeanClassOrderIsoWithTop ℤ ℚ).symm_apply_apply x⟩

end GapHahnArchimedeanClasses.Proofs
