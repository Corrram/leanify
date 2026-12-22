import GapTensorNormalization.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTensorNormalization.Proofs
open GapTensorNormalization Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i I hi N hn
  subst I N
  exact ⟨FreeMonoidalCategory.fullNormalizeIso _⟩⟩

end GapTensorNormalization.Proofs
