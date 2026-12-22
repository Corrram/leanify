import GapStructuredInitialAdjunctionRecoveryValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStructuredInitialAdjunctionRecoveryValues.Proofs
open GapStructuredInitialAdjunctionRecoveryValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  exact ((adjunctionOfStructuredArrowInitials S.G).homEquiv S.X ((leftAdjointOfStructuredArrowInitials S.G).obj S.X)).symm_apply_apply (𝟙 _)⟩

end GapStructuredInitialAdjunctionRecoveryValues.Proofs
