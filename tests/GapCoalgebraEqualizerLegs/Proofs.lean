import GapCoalgebraEqualizerLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoalgebraEqualizerLegs.Proofs
open GapCoalgebraEqualizerLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  have h : (CategoryTheory.Comonad.adj S.T).unit.app S.X = CategoryTheory.Comonad.CofreeEqualizer.ι S.X := by
    ext1
    change S.X.a ≫ S.T.map (𝟙 S.X.A) = S.X.a
    simp
  rw [h]
  exact CategoryTheory.Comonad.CofreeEqualizer.condition S.X⟩

end GapCoalgebraEqualizerLegs.Proofs
