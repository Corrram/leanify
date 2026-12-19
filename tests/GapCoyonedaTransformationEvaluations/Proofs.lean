import GapCoyonedaTransformationEvaluations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoyonedaTransformationEvaluations.Proofs
open GapCoyonedaTransformationEvaluations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  change S.f.app S.X (S.F.map (𝟙 S.X) S.x) = S.f.app S.X S.x
  rw [S.F.map_id]
  rfl⟩

end GapCoyonedaTransformationEvaluations.Proofs
