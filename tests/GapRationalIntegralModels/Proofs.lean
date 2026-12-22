import GapRationalIntegralModels.Article

namespace GapRationalIntegralModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact IntegerClosureModelEquiv.symm_apply_apply x⟩

end GapRationalIntegralModels.Proofs
