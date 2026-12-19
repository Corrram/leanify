import GapOppositeShiftedArrowRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOppositeShiftedArrowRecovery.Proofs
open GapOppositeShiftedArrowRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.s
  exact (CategoryTheory.ShiftedHom.opEquiv' (X := S.X) (Y := S.Y) S.n S.a S.b S.e).symm_apply_apply S.f⟩

end GapOppositeShiftedArrowRecovery.Proofs
