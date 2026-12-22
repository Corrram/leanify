import GapUnblockJB131.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB131.Proofs
open GapUnblockJB131 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro i
  exact Nat.cast_le.mpr (SimplexCategory.len_le_of_epi i.2.e)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact f.2.2.comm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro D
  exact Nat.cast_lt.mpr (Nat.lt_succ_self D.2.1)⟩

end GapUnblockJB131.Proofs
