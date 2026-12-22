import GapUnblockJB722.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB722.Proofs
open GapUnblockJB722 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact MeasureTheory.weightedSMul_apply z.μ z.S z.r⟩

end GapUnblockJB722.Proofs
