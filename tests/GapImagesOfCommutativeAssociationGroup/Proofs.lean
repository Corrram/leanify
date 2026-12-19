import GapImagesOfCommutativeAssociationGroup.Article

namespace GapImagesOfCommutativeAssociationGroup.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.u
  let _ : NonUnitalRing D.A := NonUnitalRing.mk D.h
  let _ : NonUnitalCommRing D.A := NonUnitalCommRing.mk D.c
  change D.y * (D.w * D.v) = D.v * (D.w * D.y)
  rw [← mul_assoc, mul_comm _ D.v, mul_comm D.y D.w]⟩

end GapImagesOfCommutativeAssociationGroup.Proofs
