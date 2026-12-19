import GapUnblockJB1391.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1391.Proofs
open GapUnblockJB1391 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (LinearMap.posSemidef_toMatrix_iff z.b).mpr z.hf⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ((LinearMap.posSemidef_toMatrix_iff z.b).mpr z.hf).trace_nonneg⟩

end GapUnblockJB1391.Proofs
