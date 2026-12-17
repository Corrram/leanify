import GapUnblockJB133.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB133.Proofs
open GapUnblockJB133 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro c
  exact c.2.2.2.2.notMem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro s
  exact Nat.cast_lt.mpr (s.2.2.2.hd.symm ▸ Nat.lt_succ_self _)⟩

end GapUnblockJB133.Proofs
