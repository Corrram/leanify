import GapIntegralMatrixData.Article

namespace GapIntegralMatrixData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact EisensteinSeries.gammaSetDivGcdSigmaEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact (ConjugatedIntegralGroup x).one_mem⟩

end GapIntegralMatrixData.Proofs
