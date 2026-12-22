import GapUnblockJB2005.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2005.Proofs
open GapUnblockJB2005 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.f.sum_partition_boxes' _ le_top z.p.toPrepartition z.h⟩

end GapUnblockJB2005.Proofs
