import GapUnblockJB1305.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1305.Proofs
open GapUnblockJB1305 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.Q.toDualProd.map_app _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact (QuadraticForm.dualProdProdIsometry (R := ℝ) (M := E) (N := E)).map_app _⟩

end GapUnblockJB1305.Proofs
