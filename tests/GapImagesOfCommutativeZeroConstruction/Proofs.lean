import GapImagesOfCommutativeZeroConstruction.Article

namespace GapImagesOfCommutativeZeroConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.z
  let _ : CommMonoidWithZero D.A := CommMonoidWithZero.mk D.h D.k
  change (D.y * D.w) ^ D.n = 0
  rw [mul_pow, D.t, zero_mul]⟩

end GapImagesOfCommutativeZeroConstruction.Proofs
