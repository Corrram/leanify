import GapUnblockJB456.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB456.Proofs
open GapUnblockJB456 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact AffineMap.homothety_apply_same p.1 (p.2 : ℝ)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  rfl⟩

end GapUnblockJB456.Proofs
