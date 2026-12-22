import GapForgetfulRestrictedCommaValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapForgetfulRestrictedCommaValues.Proofs
open GapForgetfulRestrictedCommaValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  exact ((MorphismProperty.Comma.forgetFullyFaithful S.L S.R S.P).homEquiv (X := S.X) (Y := S.Y)).symm_apply_apply _⟩

end GapForgetfulRestrictedCommaValues.Proofs
