import GapPowerSeriesIntegralModels.Article

namespace GapPowerSeriesIntegralModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.powerSeriesRingEquiv K).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.powerSeriesAlgEquiv K).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.powerSeriesEquivSubring K).symm_apply_apply x⟩

end GapPowerSeriesIntegralModels.Proofs
