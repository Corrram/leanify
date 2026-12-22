import GapUnblockJB1503.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1503.Proofs
open GapUnblockJB1503 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (Nonneg.unitsHomeomorphPos ℝ).apply_symm_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (Nonneg.unitsHomeomorphPos ℝ).symm_apply_apply _⟩

end GapUnblockJB1503.Proofs
