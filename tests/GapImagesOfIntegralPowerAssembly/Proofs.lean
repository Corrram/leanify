import GapImagesOfIntegralPowerAssembly.Article

namespace GapImagesOfIntegralPowerAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.i
  let _ := D.d
  let _ : ZPow D.A := ZPow.mk D.p
  let _ : DivInvMonoid D.A := DivInvMonoid.mk D.h D.k D.l D.t
  let _ : DivInvOneMonoid D.A := DivInvOneMonoid.mk D.u
  change D.y / (D.y ^ (0 : ℤ)) = D.y
  rw [zpow_zero, div_one]⟩

end GapImagesOfIntegralPowerAssembly.Proofs
