import GapImagesOfSemiringActions.Article

namespace GapImagesOfSemiringActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.a
  let _ := D.u
  let _ : MulDistribMulAction D.M D.A := MulDistribMulAction.mk D.i D.k
  change D.c • (D.y * 1) = D.c • D.y
  rw [MulDistribMulAction.smul_mul, MulDistribMulAction.smul_one, mul_one]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.m
  let _ := D.a
  let _ := D.u
  let _ : MulSemiringAction D.M D.A := MulSemiringAction.mk D.i D.k
  change D.c • (D.y * (D.z + D.y)) = D.c • D.y * (D.c • D.z + D.c • D.y)
  rw [MulDistribMulAction.smul_mul, smul_add]⟩

end GapImagesOfSemiringActions.Proofs
