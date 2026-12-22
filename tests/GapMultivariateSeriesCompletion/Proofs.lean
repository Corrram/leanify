import GapMultivariateSeriesCompletion.Article

namespace GapMultivariateSeriesCompletion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,⟨h⟩,x⟩
  exact (MvPowerSeries.toAdicCompletionAlgEquiv I R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,⟨h⟩,x⟩
  exact (MvPowerSeries.toAdicCompletionAlgEquiv I R).symm_apply_apply x⟩

end GapMultivariateSeriesCompletion.Proofs
