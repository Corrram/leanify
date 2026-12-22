import GapHahnPowerSeriesComparisons.Article

namespace GapHahnPowerSeriesComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro f
  exact HahnSeries.toMvPowerSeries.apply_symm_apply f⟩

end GapHahnPowerSeriesComparisons.Proofs
