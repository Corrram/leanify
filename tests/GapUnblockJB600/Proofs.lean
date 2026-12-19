import GapUnblockJB600.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB600.Proofs
open GapUnblockJB600 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ : Fact (1 ≤ z.val.p) := ⟨z.val.hp⟩
  exact MeasureTheory.lpMeasSubgroupToLpTrim_norm_map z.val.hm ⟨z.val.f, z.property⟩⟩

end GapUnblockJB600.Proofs
