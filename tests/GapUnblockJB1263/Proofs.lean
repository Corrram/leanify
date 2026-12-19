import GapUnblockJB1263.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1263.Proofs
open GapUnblockJB1263 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.s
  let h := z.P.pretrivialization_mem_atlas z.x
  exact z.P.contMDiffOn_contMDiffCoordChange h h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.s
  let h := z.P.pretrivialization_mem_atlas z.x
  exact map_zero (z.P.contMDiffCoordChange 1 (modelWithCornersSelf ℝ E) h h z.x)⟩

end GapUnblockJB1263.Proofs
