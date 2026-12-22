import GapCoyonedaShrinkLiftRecoveries.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoyonedaShrinkLiftRecoveries.Proofs
open GapCoyonedaShrinkLiftRecoveries Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact (((shrinkCoyonedaUliftFunctorIso.{0,1} (C := C)).app (Opposite.op (Opposite.op S.X))).app S.Y).hom_inv_id⟩

end GapCoyonedaShrinkLiftRecoveries.Proofs
