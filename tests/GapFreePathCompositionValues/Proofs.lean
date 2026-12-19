import GapFreePathCompositionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreePathCompositionValues.Proofs
open GapFreePathCompositionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  let := S.a
  exact (Quiv.freeMapPathsOfCompPathCompositionIso S.V).hom_inv_id⟩

end GapFreePathCompositionValues.Proofs
