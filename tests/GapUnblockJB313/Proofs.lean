import GapUnblockJB313.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB313.Proofs
open GapUnblockJB313 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.core.δ₀_concat p.edge p.tail p.compat⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact Nat.cast_pos.mpr (Nat.succ_pos p.n)⟩

end GapUnblockJB313.Proofs
