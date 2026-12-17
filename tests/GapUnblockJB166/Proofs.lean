import GapUnblockJB166.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB166.Proofs
open GapUnblockJB166 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D t
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro D F
  exact Nat.cast_nonneg _⟩

end GapUnblockJB166.Proofs
