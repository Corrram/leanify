import GapImagesOfAddCancelMonoidConstruction.Article

namespace GapImagesOfAddCancelMonoidConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ := D.r
  let _ : AddLeftCancelMonoid D.A := AddLeftCancelMonoid.mk
  let _ : AddCancelMonoid D.A := AddCancelMonoid.mk
  let _ : AddRightCancelMonoid D.A := AddRightCancelMonoid.mk
  change D.b + (D.y + D.d) = (D.b + D.z) + D.d ↔ D.y = D.z
  rw [add_assoc]
  exact ⟨fun h => add_right_cancel (add_left_cancel h), fun h => by rw [h]⟩⟩

end GapImagesOfAddCancelMonoidConstruction.Proofs
