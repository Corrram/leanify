import GapUnblockJB539.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB539.Proofs
open GapUnblockJB539 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact TensorProduct.directSumLeft_tmul_lof ℝ ℝ (M₁ := fun _ : ℕ => E) p.i p.x p.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact TensorProduct.directSumRight_tmul_lof ℝ ℝ (M₂ := fun _ : ℕ => E) p.x p.j p.y⟩

end GapUnblockJB539.Proofs
