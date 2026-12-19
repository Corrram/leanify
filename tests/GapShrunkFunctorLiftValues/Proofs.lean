import GapShrunkFunctorLiftValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShrunkFunctorLiftValues.Proofs
open GapShrunkFunctorLiftValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  change equivShrink (S.F.obj S.X) ((equivShrink (S.F.obj S.X)).symm S.x) = _
  exact Equiv.apply_symm_apply _ _⟩

end GapShrunkFunctorLiftValues.Proofs
