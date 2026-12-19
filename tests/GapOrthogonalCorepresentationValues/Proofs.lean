import GapOrthogonalCorepresentationValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrthogonalCorepresentationValues.Proofs
open GapOrthogonalCorepresentationValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.d
  let := S.e
  let := S.u
  let := S.v
  let := S.z
  exact ((OrthogonalReflection.corepresentableBy S.Z S.h).homEquiv (Y := S.A)).symm_apply_apply⟩

end GapOrthogonalCorepresentationValues.Proofs
