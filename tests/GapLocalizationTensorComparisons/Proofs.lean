import GapLocalizationTensorComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationTensorComparisons.Proofs
open GapLocalizationTensorComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h S
  let := S.a
  let := S.b
  exact (Localization.Monoidal.μ S.L S.W S.e S.X S.Y).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h S
  let := S.a
  let := S.b
  exact (Localization.Monoidal.μ S.L S.W S.e S.X S.Y).inv_hom_id⟩

end GapLocalizationTensorComparisons.Proofs
