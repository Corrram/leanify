import GapUnblockJB672.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB672.Proofs
open GapUnblockJB672 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z s h
  apply (Set.ext h).trans
  exact (Set.inter_eq_self_of_subset_left Metric.maximalSeparatedSet_subset).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact Metric.isSeparated_maximalSeparatedSet⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact Metric.isCover_maximalSeparatedSet z.finite⟩

end GapUnblockJB672.Proofs
