import GapCoveringDescentArrowRecoveryValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveringDescentArrowRecoveryValues.Proofs
open GapCoveringDescentArrowRecoveryValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  exact (S.F.fullyFaithfulToDescentData S.a S.k).preimage_map S.u⟩

end GapCoveringDescentArrowRecoveryValues.Proofs
