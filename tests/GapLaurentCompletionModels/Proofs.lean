import GapLaurentCompletionModels.Article

namespace GapLaurentCompletionModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.LaurentSeriesRingEquiv K).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.LaurentSeriesAlgEquiv K).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.comparePkg K).apply_symm_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.ratfuncAdicComplRingEquiv K).apply_symm_apply x⟩

end GapLaurentCompletionModels.Proofs
