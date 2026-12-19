import GapDayInternalCoevaluationComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDayInternalCoevaluationComponents.Proofs
open GapDayInternalCoevaluationComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.v
  let := S.n
  let := S.w
  let := S.d
  exact S.a.coev_app_π S.X S.Y⟩

end GapDayInternalCoevaluationComponents.Proofs
