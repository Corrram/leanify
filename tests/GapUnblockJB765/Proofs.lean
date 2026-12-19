import GapUnblockJB765.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB765.Proofs
open GapUnblockJB765 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  simpa only [Set.inter_self] using p.h (Set.left_mem_Icc.mpr p.hab) (Set.right_mem_Icc.mpr p.hab)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact p.h.smul_eq_self_iff⟩

end GapUnblockJB765.Proofs
