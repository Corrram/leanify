import GapForgetfulConeComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapForgetfulConeComparisons.Proofs
open GapForgetfulConeComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact CategoryTheory.Category.id_comp (S.2.2.1.π.app S.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  exact CategoryTheory.Category.comp_id (S.2.2.1.ι.app S.2.2.2)⟩

end GapForgetfulConeComparisons.Proofs
