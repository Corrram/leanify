import GapUnblockJB286.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB286.Proofs
open GapUnblockJB286 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x
  exact x.p.tag_mem_Icc x.J⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨ι,M,m,I,g⟩
  exact g.sum_partition_boxes'⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro P h
  exact BoxIntegral.Box.disjoint_withBotCoe.mpr h⟩

end GapUnblockJB286.Proofs
