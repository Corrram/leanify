import GapImagesOfCommutativeDistributionGroup.Article

namespace GapImagesOfCommutativeDistributionGroup.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.u
  let _ := D.m
  let _ : NonUnitalNonAssocRing D.A := NonUnitalNonAssocRing.mk D.l D.r D.z D.t
  let _ : NonUnitalNonAssocCommRing D.A := NonUnitalNonAssocCommRing.mk D.c
  change (D.y + D.w) * D.v = D.v * D.y + D.v * D.w
  rw [mul_comm, mul_add]⟩

end GapImagesOfCommutativeDistributionGroup.Proofs
