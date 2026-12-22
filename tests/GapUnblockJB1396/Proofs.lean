import GapUnblockJB1396.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1396.Proofs
open GapUnblockJB1396 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ((someContDiffBumpBase ℝ).eq_one z.R z.h 0 (by simp)).trans ((ContDiffBumpBase.ofInnerProductSpace ℝ).eq_one z.R z.h 0 (by simp)).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((someContDiffBumpBase ℝ).support z.R z.h).trans ((ContDiffBumpBase.ofInnerProductSpace ℝ).support z.R z.h).symm⟩

end GapUnblockJB1396.Proofs
