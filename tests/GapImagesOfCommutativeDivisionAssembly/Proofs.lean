import GapImagesOfCommutativeDivisionAssembly.Article

namespace GapImagesOfCommutativeDivisionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ : DivisionMonoid D.A := DivisionMonoid.mk D.i D.h D.k
  let _ : DivisionCommMonoid D.A := DivisionCommMonoid.mk D.c
  change (D.y * D.z)⁻¹ = D.y⁻¹ * D.z⁻¹
  rw [D.h, mul_comm]⟩

end GapImagesOfCommutativeDivisionAssembly.Proofs
