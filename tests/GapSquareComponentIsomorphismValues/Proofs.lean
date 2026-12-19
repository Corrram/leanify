import GapSquareComponentIsomorphismValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSquareComponentIsomorphismValues.Proofs
open GapSquareComponentIsomorphismValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact (Square.isoMk (sq₁ := S.A) (sq₂ := S.B) S.i S.j S.k S.l S.h S.u S.v S.w).hom_inv_id⟩

end GapSquareComponentIsomorphismValues.Proofs
