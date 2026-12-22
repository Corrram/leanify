import GapJacobianAdditionScaleValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapJacobianAdditionScaleValues.Proofs
open GapJacobianAdditionScaleValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  change -( (S.P 1 * S.Q 2 ^ 3 - S.Q 1 * S.P 2 ^ 3) / (S.P 2 * S.Q 2)) * (S.P 2 * S.Q 2) = _
  exact (neg_mul _ _).trans (congrArg Neg.neg (div_mul_cancel₀ _ (mul_ne_zero S.h S.k)))⟩

end GapJacobianAdditionScaleValues.Proofs
