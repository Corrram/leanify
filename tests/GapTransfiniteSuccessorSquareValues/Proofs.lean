import GapTransfiniteSuccessorSquareValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteSuccessorSquareValues.Proofs
open GapTransfiniteSuccessorSquareValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.b
  let := S.s
  let := S.w
  exact (HasLiftingProperty.transfiniteComposition.wellOrderInductionData S.c (p := S.p) S.f S.g S.h).map_succ S.j S.hj S.x⟩

end GapTransfiniteSuccessorSquareValues.Proofs
