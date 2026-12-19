import GapImagesOfPolynomialPointEvaluation.Article

namespace GapImagesOfPolynomialPointEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  simp [MvPolynomial.evalₗ, MvPolynomial.aevalTower]⟩

end GapImagesOfPolynomialPointEvaluation.Proofs
