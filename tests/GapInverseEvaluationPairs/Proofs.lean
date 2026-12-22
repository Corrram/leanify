import GapInverseEvaluationPairs.Article

namespace GapInverseEvaluationPairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,e,x⟩
  exact e.symm_apply_apply x⟩

end GapInverseEvaluationPairs.Proofs
