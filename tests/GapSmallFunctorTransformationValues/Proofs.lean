import GapSmallFunctorTransformationValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSmallFunctorTransformationValues.Proofs
open GapSmallFunctorTransformationValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.u
  let := S.v
  change equivShrink.{0} _ (S.a.app S.X ((equivShrink.{0} _).symm (equivShrink.{0} _ S.x))) = _
  rw [Equiv.symm_apply_apply]⟩

end GapSmallFunctorTransformationValues.Proofs
