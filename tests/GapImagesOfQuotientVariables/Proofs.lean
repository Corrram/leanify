import GapImagesOfQuotientVariables.Article

namespace GapImagesOfQuotientVariables.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact MvPolynomial.eval₂Hom_X' _ _ D.i⟩

end GapImagesOfQuotientVariables.Proofs
