import GapImagesOfTwoSidedInverse.Article

namespace GapImagesOfTwoSidedInverse.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ : Invertible D.y := Invertible.mk D.z D.h D.k
  change ⅟D.y * (D.y * D.w) = D.w
  rw [← mul_assoc, invOf_mul_self, one_mul]⟩

end GapImagesOfTwoSidedInverse.Proofs
