import GapUnblockJB1227.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1227.Proofs
open GapUnblockJB1227 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (mem_baseSet_trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact map_add ((trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x).localFrameCoeff (modelWithCornersSelf ℝ E) z.b z.i z.x) _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact map_zero ((trivializationAt E (TangentSpace (modelWithCornersSelf ℝ E) : E → Type) z.x).localFrameCoeff (modelWithCornersSelf ℝ E) z.b z.i z.x)⟩

end GapUnblockJB1227.Proofs
