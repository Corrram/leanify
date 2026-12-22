import GapConvergentCurveSeries.Article

namespace GapConvergentCurveSeries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, ⟨n⟩, W, s, h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, f, ⟨n⟩, W, s, h⟩
  exact Summable.hasSum h⟩

end GapConvergentCurveSeries.Proofs
