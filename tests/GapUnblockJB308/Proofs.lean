import GapUnblockJB308.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB308.Proofs
open GapUnblockJB308 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x
  exact Nat.cast_nonneg _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro i
  exact Nat.cast_nonneg _⟩

end GapUnblockJB308.Proofs
