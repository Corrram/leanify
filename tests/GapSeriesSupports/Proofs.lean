import GapSeriesSupports.Article

namespace GapSeriesSupports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, X, s, m, f⟩
  exact MvPowerSeries.coeff_truncFinset_of_mem f m.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, n, f⟩
  exact MvPowerSeries.lexOrder_eq_top_iff_eq_zero f⟩

end GapSeriesSupports.Proofs
