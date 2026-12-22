import GapRestrictedPushoutCompositionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedPushoutCompositionValues.Proofs
open GapRestrictedPushoutCompositionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.c
  let := S.d
  let := S.e
  let := S.u
  let := S.v
  exact (MorphismProperty.Under.pushoutComp (P := S.P) (Q := S.Q) S.f S.g (S.f ≫ S.g) rfl).hom_inv_id⟩

end GapRestrictedPushoutCompositionValues.Proofs
