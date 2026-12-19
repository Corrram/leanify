import GapUnblockJB1515.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1515.Proofs
open GapUnblockJB1515 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact TopologicalSpace.GenerateOpen.basic z.T z.ht⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact Set.Subset.antisymm z.h (fun S h => TopologicalSpace.GenerateOpen.basic S h)⟩

end GapUnblockJB1515.Proofs
