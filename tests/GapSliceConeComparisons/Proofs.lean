import GapSliceConeComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSliceConeComparisons.Proofs
open GapSliceConeComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (CategoryTheory.Over.conePostIso A.2.1 A.2.2.2).hom_inv_id_app A.2.2.1⟩

end GapSliceConeComparisons.Proofs
