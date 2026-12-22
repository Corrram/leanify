import GapRationalIntermediateFields.Article

namespace GapRationalIntermediateFields.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ x
  exact RatFunc.minpolyX_aeval_X x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ x
  exact congrArg (fun y => (x.1,y)) ((RatFunc.IntermediateField.adjoinXEquiv x.1).apply_symm_apply x.2)⟩

end GapRationalIntermediateFields.Proofs
