import GapAdjustedCounitTriangleValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjustedCounitTriangleValues.Proofs
open GapAdjustedCounitTriangleValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact Bicategory.adjointifyCounit_left_triangle S.u S.e⟩

end GapAdjustedCounitTriangleValues.Proofs
