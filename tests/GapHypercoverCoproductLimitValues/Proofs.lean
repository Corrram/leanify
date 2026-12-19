import GapHypercoverCoproductLimitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHypercoverCoproductLimitValues.Proofs
open GapHypercoverCoproductLimitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.l
  let := S.r
  exact ⟨(S.E.isLimitMultiforkEquivIsLimitFork S.u S.v S.P).symm_apply_apply _, (S.E.isLimitSigmaOfIsColimitEquiv S.u S.v S.P).apply_symm_apply _⟩⟩

end GapHypercoverCoproductLimitValues.Proofs
