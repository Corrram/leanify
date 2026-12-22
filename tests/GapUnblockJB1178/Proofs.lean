import GapUnblockJB1178.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1178.Proofs
open GapUnblockJB1178 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rw [memPartitionSet_zero, memPartition_zero, Set.sUnion_singleton]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact ProbabilityTheory.measurableSet_partitionFiltration_memPartitionSet z.h z.n z.x⟩

end GapUnblockJB1178.Proofs
