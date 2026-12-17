import GapUnblockJB162.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB162.Proofs
open GapUnblockJB162 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro Q _ a
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro Q _ a
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro Q _ p
  exact Nat.cast_nonneg p.2.2.length⟩

end GapUnblockJB162.Proofs
