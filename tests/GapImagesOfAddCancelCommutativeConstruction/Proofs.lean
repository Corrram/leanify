import GapImagesOfAddCancelCommutativeConstruction.Article

namespace GapImagesOfAddCancelCommutativeConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ : AddCancelCommMonoid D.A := AddCancelCommMonoid.mk
  change D.y + D.b = D.z + D.b ↔ D.y = D.z
  exact ⟨fun h => add_right_cancel h, fun h => by rw [h]⟩⟩

end GapImagesOfAddCancelCommutativeConstruction.Proofs
