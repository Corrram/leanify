import GapUnblockJB503.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB503.Proofs
open GapUnblockJB503 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact ProbabilityTheory.BrownianReal.covariance_eval_projectiveFamily p.I p.s p.t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact ProbabilityTheory.BrownianReal.posSemidef_covMatrix p.I⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  exact ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily p.I⟩

end GapUnblockJB503.Proofs
