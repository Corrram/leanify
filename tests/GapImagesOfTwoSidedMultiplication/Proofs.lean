import GapImagesOfTwoSidedMultiplication.Article

namespace GapImagesOfTwoSidedMultiplication.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  exact (mul_assoc D.p D.v D.q).symm⟩

end GapImagesOfTwoSidedMultiplication.Proofs
