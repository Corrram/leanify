import GapFunctorEvaluationComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorEvaluationComparisons.Proofs
open GapFunctorEvaluationComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.2.2.1.down
  exact (CategoryTheory.Limits.limitObjIsoLimitCompEvaluation A.2.2.2.1 A.2.2.2.2).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  let _ := A.2.2.1.down
  exact (CategoryTheory.Limits.colimitObjIsoColimitCompEvaluation A.2.2.2.1 A.2.2.2.2).isIso_hom⟩

end GapFunctorEvaluationComparisons.Proofs
