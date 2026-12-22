import GapImagesOfDpowAssembly.Article

namespace GapImagesOfDpowAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact (DividedPowers.mk (I := D.I) D.f D.d D.e D.o D.t D.p D.s D.m D.c).factorial_mul_dpow_eq_pow D.h⟩

end GapImagesOfDpowAssembly.Proofs
