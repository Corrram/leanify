import GapUnblockJB1226.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1226.Proofs
open GapUnblockJB1226 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x).localFrameCoeff_apply_of_mem_baseSet z.b (mem_baseSet_trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x) z.s z.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact (trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x).localFrame_apply_of_mem_baseSet z.b (mem_baseSet_trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x)⟩

end GapUnblockJB1226.Proofs
