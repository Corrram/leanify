import GapUnblockJB893.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB893.Proofs
open GapUnblockJB893 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.fin
  exact z.μ.toBoxAdditive.sum_partition_boxes le_top z.hp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.fin
  exact z.hf.toBoxAdditive.sum_partition_boxes le_rfl z.hp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.fin
  exact z.hf.to_subbox z.sub⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact BoxIntegral.BoxAdditiveMap.sum_partition_boxes _ le_rfl z.hp⟩

end GapUnblockJB893.Proofs
