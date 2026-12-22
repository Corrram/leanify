import GapImagesOfMonoidAbsorption.Article

namespace GapImagesOfMonoidAbsorption.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.z
  let _ : MonoidWithZero D.A := MonoidWithZero.mk D.h D.k
  change (D.y * 0) ^ (D.n + 1) = 0
  rw [pow_succ, mul_zero, mul_zero]⟩

end GapImagesOfMonoidAbsorption.Proofs
