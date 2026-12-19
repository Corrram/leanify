import GapImagesOfCounit.Article

namespace GapImagesOfCounit.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  exact MvPolynomial.ACounit_X D.R D.v⟩

end GapImagesOfCounit.Proofs
