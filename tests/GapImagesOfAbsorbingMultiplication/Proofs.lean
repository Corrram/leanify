import GapImagesOfAbsorbingMultiplication.Article

namespace GapImagesOfAbsorbingMultiplication.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.o
  let _ := D.z
  let _ : MulZeroClass D.A := MulZeroClass.mk D.i D.j
  change (D.y * 0) * D.w = 0
  rw [mul_zero, zero_mul]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.m
  let _ := D.o
  let _ := D.z
  let _ : MulOneClass D.A := MulOneClass.mk D.h D.k
  let _ : MulZeroOneClass D.A := MulZeroOneClass.mk D.i D.j
  change (1 * D.y) * (0 * 1) = 0
  rw [one_mul, mul_one, mul_zero]⟩

end GapImagesOfAbsorbingMultiplication.Proofs
