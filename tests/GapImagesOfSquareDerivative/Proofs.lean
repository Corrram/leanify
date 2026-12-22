import GapImagesOfSquareDerivative.Article

namespace GapImagesOfSquareDerivative.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  change D.d (D.y ^ 2) = _
  rw [pow_two, D.k, two_mul, add_mul]
  rfl⟩

end GapImagesOfSquareDerivative.Proofs
