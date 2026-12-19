import GapImagesOfPolynomialDegrees.Article

namespace GapImagesOfPolynomialDegrees.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.n
  let _ := D.z
  exact Polynomial.degree_mul⟩

end GapImagesOfPolynomialDegrees.Proofs
