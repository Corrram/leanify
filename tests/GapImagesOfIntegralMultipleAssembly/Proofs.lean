import GapImagesOfIntegralMultipleAssembly.Article

namespace GapImagesOfIntegralMultipleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.i
  let _ := D.d
  let _ : ZSMul D.A := ZSMul.mk D.p
  let _ : SubNegMonoid D.A := SubNegMonoid.mk D.h D.k D.l D.t
  let _ : SubNegZeroMonoid D.A := SubNegZeroMonoid.mk D.u
  change D.y - (0 : ℤ) • D.y = D.y
  rw [zero_zsmul, sub_zero]⟩

end GapImagesOfIntegralMultipleAssembly.Proofs
