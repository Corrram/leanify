import GapUnblockJB540.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB540.Proofs
open GapUnblockJB540 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact TensorProduct.directSum_lof_tmul_lof ℝ ℝ (M₁ := fun _ : ℕ => E) (M₂ := fun _ : ℕ => E) p.i p.x p.j p.y⟩

end GapUnblockJB540.Proofs
