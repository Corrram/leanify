import GapImagesOfCancelMonoidConstruction.Article

namespace GapImagesOfCancelMonoidConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ := D.r
  let _ : LeftCancelMonoid D.A := LeftCancelMonoid.mk
  let _ : CancelMonoid D.A := CancelMonoid.mk
  let _ : RightCancelMonoid D.A := RightCancelMonoid.mk
  change D.b * (D.y * D.d) = (D.b * D.z) * D.d ↔ D.y = D.z
  rw [mul_assoc]
  exact ⟨fun h => mul_right_cancel (mul_left_cancel h), fun h => by rw [h]⟩⟩

end GapImagesOfCancelMonoidConstruction.Proofs
