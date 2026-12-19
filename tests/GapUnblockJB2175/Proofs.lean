import GapUnblockJB2175.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2175.Proofs
open GapUnblockJB2175 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ : PartialOrder ℂ := Complex.partialOrder; let _ : StarOrderedRing ℂ := @RCLike.toStarOrderedRing ℂ inferInstance; exact z.f.map_cstarMatrix_nonneg' z.n z.M z.h⟩

end GapUnblockJB2175.Proofs
