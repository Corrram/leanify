import GapImagesOfPowerConstruction.Article

namespace GapImagesOfPowerConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.u
  let _ : NPow D.A := NPow.mk D.p
  let _ : Monoid D.A := Monoid.mk D.h D.i D.k D.l D.t
  let _ : CommMonoid D.A := CommMonoid.mk D.c
  change (D.y * D.z) ^ D.n = D.y ^ D.n * D.z ^ D.n
  exact mul_pow _ _ _⟩

end GapImagesOfPowerConstruction.Proofs
