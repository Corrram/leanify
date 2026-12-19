import GapImagesOfCancelCommutativeConstruction.Article

namespace GapImagesOfCancelCommutativeConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ : CancelCommMonoid D.A := CancelCommMonoid.mk
  change D.y * D.b = D.z * D.b ↔ D.y = D.z
  exact ⟨fun h => mul_right_cancel h, fun h => by rw [h]⟩⟩

end GapImagesOfCancelCommutativeConstruction.Proofs
