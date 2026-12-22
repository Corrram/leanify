import GapImagesOfPolynomialPermutation.Article

namespace GapImagesOfPolynomialPermutation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact (MvPolynomial.comapEquiv (MvPolynomial.renameEquiv D.R D.e)).symm_apply_apply D.t⟩

end GapImagesOfPolynomialPermutation.Proofs
