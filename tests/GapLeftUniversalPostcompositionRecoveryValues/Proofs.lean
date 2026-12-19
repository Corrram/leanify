import GapLeftUniversalPostcompositionRecoveryValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeftUniversalPostcompositionRecoveryValues.Proofs
open GapLeftUniversalPostcompositionRecoveryValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.ch
  let := S.e
  let := S.p
  exact (Functor.LeftExtension.isUniversalPostcomp₁Equiv S.G S.i S.F S.A).symm_apply_apply _⟩

end GapLeftUniversalPostcompositionRecoveryValues.Proofs
