import GapOrthogonalReflectionCoproductLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrthogonalReflectionCoproductLegs.Proofs
open GapOrthogonalReflectionCoproductLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.r
  exact ⟨OrthogonalReflection.D₁.ιLeft_comp_l S.f S.h S.g, OrthogonalReflection.D₁.ιLeft_comp_t S.f S.h S.g⟩⟩

end GapOrthogonalReflectionCoproductLegs.Proofs
