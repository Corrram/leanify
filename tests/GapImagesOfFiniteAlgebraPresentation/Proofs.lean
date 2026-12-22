import GapImagesOfFiniteAlgebraPresentation.Article

namespace GapImagesOfFiniteAlgebraPresentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact Ideal.Quotient.eq_zero_iff_mem⟩

end GapImagesOfFiniteAlgebraPresentation.Proofs
