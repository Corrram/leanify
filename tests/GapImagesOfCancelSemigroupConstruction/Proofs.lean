import GapImagesOfCancelSemigroupConstruction.Article

namespace GapImagesOfCancelSemigroupConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ := D.r
  let _ : LeftCancelSemigroup D.A := LeftCancelSemigroup.mk
  let _ : RightCancelSemigroup D.A := RightCancelSemigroup.mk
  change D.b * (D.y * D.d) = D.b * (D.z * D.d) ↔ D.y = D.z
  exact ⟨fun h => mul_right_cancel (mul_left_cancel h), fun h => by rw [h]⟩⟩

end GapImagesOfCancelSemigroupConstruction.Proofs
