import GapTwoSidedIsoRecoveryValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTwoSidedIsoRecoveryValues.Proofs
open GapTwoSidedIsoRecoveryValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact ((Iso.isoCongrLeft (Y := S.X) S.f).trans (Iso.isoCongrRight (X := S.B) S.g)).symm_apply_apply _⟩

end GapTwoSidedIsoRecoveryValues.Proofs
