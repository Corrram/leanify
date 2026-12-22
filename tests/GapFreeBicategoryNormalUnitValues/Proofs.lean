import GapFreeBicategoryNormalUnitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreeBicategoryNormalUnitValues.Proofs
open GapFreeBicategoryNormalUnitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact FreeBicategory.locally_thin (B := C) (a := S.X) (b := S.Y) _ _ |>.elim _ _⟩

end GapFreeBicategoryNormalUnitValues.Proofs
