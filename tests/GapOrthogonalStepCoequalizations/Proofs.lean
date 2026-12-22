import GapOrthogonalStepCoequalizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrthogonalStepCoequalizations.Proofs
open GapOrthogonalStepCoequalizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.d
  let := S.e
  exact OrthogonalReflection.D₂.condition S.f S.hf S.w⟩

end GapOrthogonalStepCoequalizations.Proofs
