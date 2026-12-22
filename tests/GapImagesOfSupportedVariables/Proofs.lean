import GapImagesOfSupportedVariables.Article

namespace GapImagesOfSupportedVariables.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact MvPolynomial.supportedEquivMvPolynomial_symm_X D.S D.i⟩

end GapImagesOfSupportedVariables.Proofs
