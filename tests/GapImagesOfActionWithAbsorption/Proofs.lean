import GapImagesOfActionWithAbsorption.Article

namespace GapImagesOfActionWithAbsorption.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.z
  let _ := D.u
  let _ : SemigroupAction D.M D.A := SemigroupAction.mk D.h
  let _ : MulAction D.M D.A := MulAction.mk D.k
  let _ : MulActionWithZero D.M D.A := MulActionWithZero.mk D.i D.j
  change (D.c * 0) • D.y = 0
  rw [mul_smul, zero_smul, smul_zero]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.m
  let _ := D.z
  let _ := D.u
  let _ : SMulZeroClass D.M D.A := SMulZeroClass.mk D.i
  let _ : SMulWithZero D.M D.A := SMulWithZero.mk D.j
  change D.c • (0 : D.M) • D.y = 0
  rw [zero_smul, smul_zero]⟩

end GapImagesOfActionWithAbsorption.Proofs
