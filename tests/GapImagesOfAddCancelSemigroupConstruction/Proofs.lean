import GapImagesOfAddCancelSemigroupConstruction.Article

namespace GapImagesOfAddCancelSemigroupConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ := D.r
  let _ : AddLeftCancelSemigroup D.A := AddLeftCancelSemigroup.mk
  let _ : AddRightCancelSemigroup D.A := AddRightCancelSemigroup.mk
  change D.b + (D.y + D.d) = D.b + (D.z + D.d) ↔ D.y = D.z
  exact ⟨fun h => add_right_cancel (add_left_cancel h), fun h => by rw [h]⟩⟩

end GapImagesOfAddCancelSemigroupConstruction.Proofs
