import GapUnblockJB602.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB602.Proofs
open GapUnblockJB602 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.meas
  let _ := z.borelE
  let _ := z.complete
  exact ProbabilityTheory.covarianceOperator_inner z.finite z.x z.y⟩

end GapUnblockJB602.Proofs
