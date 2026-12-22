import GapAlgebraCoequalizerLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAlgebraCoequalizerLegs.Proofs
open GapAlgebraCoequalizerLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  have h : (CategoryTheory.Monad.adj S.T).counit.app S.X = CategoryTheory.Monad.FreeCoequalizer.π S.X := by
    ext1
    change S.T.map (𝟙 S.X.A) ≫ S.X.a = S.X.a
    simp
  rw [h]
  exact CategoryTheory.Monad.FreeCoequalizer.condition S.X⟩

end GapAlgebraCoequalizerLegs.Proofs
