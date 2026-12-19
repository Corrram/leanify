import GapLaurentCoefficientTests.Article

namespace GapLaurentCoefficientTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,x,n⟩
  exact LaurentSeries.powerSeriesPart_coeff x n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,x⟩
  exact (LaurentSeries.powerSeriesEquivSubring K).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,x⟩
  rfl⟩

end GapLaurentCoefficientTests.Proofs
