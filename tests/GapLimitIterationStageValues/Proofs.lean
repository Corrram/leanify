import GapLimitIterationStageValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLimitIterationStageValues.Proofs
open GapLimitIterationStageValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.b
  let := S.s
  let := S.w
  let := S.t
  exact SmallObject.SuccStruct.Iteration.mkOfLimit.functor_obj S.h S.iter S.i S.k (S.iter S.i S.k) le_rfl⟩

end GapLimitIterationStageValues.Proofs
