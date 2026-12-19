import GapSmallObjectMkOfLimitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSmallObjectMkOfLimitValues.Proofs
open GapSmallObjectMkOfLimitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.b
  let := S.s
  let := S.w
  let := S.h
  exact (SmallObject.SuccStruct.Iteration.mkOfLimit (Φ := S.Φ) S.hj S.T).obj_bot⟩

end GapSmallObjectMkOfLimitValues.Proofs
