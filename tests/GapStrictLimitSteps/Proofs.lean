import GapStrictLimitSteps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStrictLimitSteps.Proofs
open GapStrictLimitSteps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  exact CategoryTheory.ObjectProperty.strictLimitsClosureStep_monotone (fun i => (S.J i : Type)) (P := S.P) (Q := S.Q) h⟩

end GapStrictLimitSteps.Proofs
