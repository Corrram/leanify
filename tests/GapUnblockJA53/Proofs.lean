import GapUnblockJA53.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA53.Proofs
open GapUnblockJA53 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact (map_mul _ _ _).symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ c d S _ _ u hc hd; exact mul_mem hc hd⟩

end GapUnblockJA53.Proofs
