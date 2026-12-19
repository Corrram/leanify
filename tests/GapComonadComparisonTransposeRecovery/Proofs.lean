import GapComonadComparisonTransposeRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapComonadComparisonTransposeRecovery.Proofs
open GapComonadComparisonTransposeRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.h
  exact ((CategoryTheory.Comonad.ComonadicityInternal.comparisonAdjunction S.u).homEquiv S.Y S.X).symm_apply_apply S.f⟩

end GapComonadComparisonTransposeRecovery.Proofs
