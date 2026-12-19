import GapUnblockJB601.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB601.Proofs
open GapUnblockJB601 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.meas
  let _ := z.borelE
  let _ := z.complete
  let _ := z.prob
  exact ProbabilityTheory.covarianceBilin_apply z.finite z.x z.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.meas
  let _ := z.borelE
  exact ProbabilityTheory.covarianceBilin_self_nonneg z.x⟩

end GapUnblockJB601.Proofs
