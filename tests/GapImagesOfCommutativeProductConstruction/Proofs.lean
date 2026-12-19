import GapImagesOfCommutativeProductConstruction.Article

namespace GapImagesOfCommutativeProductConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ : Semigroup D.A := Semigroup.mk D.h
  let _ : CommSemigroup D.A := CommSemigroup.mk D.c
  change D.y * (D.z * D.w) = D.z * (D.y * D.w)
  exact mul_left_comm _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.m
  let _ : CommMagma D.A := CommMagma.mk D.c
  change (D.y * D.z) * D.w = D.w * (D.z * D.y)
  rw [mul_comm _ D.w, mul_comm D.y D.z]⟩

end GapImagesOfCommutativeProductConstruction.Proofs
