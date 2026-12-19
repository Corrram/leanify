import GapTransposedConeRecoveryValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransposedConeRecoveryValues.Proofs
open GapTransposedConeRecoveryValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.j
  apply NatTrans.ext
  funext i
  exact (S.a.homEquiv S.X (S.K.obj i)).symm_apply_apply (S.t.app i)⟩

end GapTransposedConeRecoveryValues.Proofs
