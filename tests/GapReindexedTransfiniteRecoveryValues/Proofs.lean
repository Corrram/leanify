import GapReindexedTransfiniteRecoveryValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReindexedTransfiniteRecoveryValues.Proofs
open GapReindexedTransfiniteRecoveryValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.c
  let := S.d
  let := S.u
  let := S.v
  let := S.w
  let := S.z
  exact (MorphismProperty.TransfiniteCompositionOfShape.ofOrderIso S.h S.e).fac⟩

end GapReindexedTransfiniteRecoveryValues.Proofs
