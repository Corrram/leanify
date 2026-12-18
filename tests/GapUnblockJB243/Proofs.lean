import GapUnblockJB243.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB243.Proofs
open GapUnblockJB243 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ b
  exact Quotient.exists_rep b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ A
  exact Nat.cast_nonneg (Module.finrank K A)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ x
  exact Algebra.IsAlgebraic.isAlgebraic x⟩

end GapUnblockJB243.Proofs
