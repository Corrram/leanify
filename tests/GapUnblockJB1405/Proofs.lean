import GapUnblockJB1405.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1405.Proofs
open GapUnblockJB1405 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact Cardinal.cantorFunction_le z.pos.le (z.h.trans (by norm_num : (1 : ℝ) / 2 < 1)) z.le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Cardinal.cantorFunction_injective z.pos z.h⟩

end GapUnblockJB1405.Proofs
