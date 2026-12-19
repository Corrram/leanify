import GapRestrictedPushoutAdjunctionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedPushoutAdjunctionValues.Proofs
open GapRestrictedPushoutAdjunctionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.c
  let := S.d
  let := S.e
  let := S.w
  exact ((MorphismProperty.Under.mapPushoutAdj S.P S.Q S.f S.u S.v).homEquiv S.A S.B).symm_apply_apply⟩

end GapRestrictedPushoutAdjunctionValues.Proofs
