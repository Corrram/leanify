import GapImagesOfAbsorbingSemigroupConstruction.Article

namespace GapImagesOfAbsorbingSemigroupConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.z
  let _ : SemigroupWithZero D.A := SemigroupWithZero.mk D.h D.k
  change D.y * (D.w * D.v) = 0
  rw [← mul_assoc, D.t, zero_mul]⟩

end GapImagesOfAbsorbingSemigroupConstruction.Proofs
