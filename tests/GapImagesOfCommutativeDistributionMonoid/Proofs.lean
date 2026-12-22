import GapImagesOfCommutativeDistributionMonoid.Article

namespace GapImagesOfCommutativeDistributionMonoid.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.u
  let _ := D.m
  let _ : NonUnitalNonAssocSemiring D.A := NonUnitalNonAssocSemiring.mk D.l D.r D.z D.t
  let _ : NonUnitalNonAssocCommSemiring D.A := NonUnitalNonAssocCommSemiring.mk D.c
  change (D.y + D.w) * D.v = D.v * D.y + D.v * D.w
  rw [mul_comm, mul_add]⟩

end GapImagesOfCommutativeDistributionMonoid.Proofs
