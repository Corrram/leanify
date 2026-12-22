import GapImagesOfGeneratorInverses.Article

namespace GapImagesOfGeneratorInverses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact (MvPolynomial.mvPolynomialEquivMvPolynomial D.R D.I D.J D.R D.f D.g D.h D.k D.l D.m).symm_apply_apply D.p⟩

end GapImagesOfGeneratorInverses.Proofs
