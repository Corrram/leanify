import GapImagesOfCommutativeSumConstruction.Article

namespace GapImagesOfCommutativeSumConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.z
  let _ : AddZeroClass D.A := AddZeroClass.mk D.h D.k
  let _ : AddCommMagma D.A := AddCommMagma.mk D.c
  change (0 + D.y) + (D.w + 0) = D.w + D.y
  rw [zero_add, add_zero, add_comm]⟩

end GapImagesOfCommutativeSumConstruction.Proofs
