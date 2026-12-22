import GapUnblockJB1473.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1473.Proofs
open GapUnblockJB1473 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact fun _ => rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (RestrictedProduct.unitsEquiv (fun _ : z.I => ℝ) (B := z.B) (𝓕 := z.F)).symm_apply_apply _⟩

end GapUnblockJB1473.Proofs
