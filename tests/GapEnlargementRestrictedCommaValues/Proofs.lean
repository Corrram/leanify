import GapEnlargementRestrictedCommaValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnlargementRestrictedCommaValues.Proofs
open GapEnlargementRestrictedCommaValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.a
  let := S.b
  exact ((MorphismProperty.Comma.fullyFaithfulChangeProp (Q := S.Q) (W := S.W) S.L S.R S.i).homEquiv (X := S.X) (Y := S.Y)).symm_apply_apply _⟩

end GapEnlargementRestrictedCommaValues.Proofs
