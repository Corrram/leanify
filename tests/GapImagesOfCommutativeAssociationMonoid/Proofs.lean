import GapImagesOfCommutativeAssociationMonoid.Article

namespace GapImagesOfCommutativeAssociationMonoid.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.u
  let _ : NonUnitalSemiring D.A := NonUnitalSemiring.mk D.h
  let _ : NonUnitalCommSemiring D.A := NonUnitalCommSemiring.mk D.c
  change D.y * (D.w * D.v) = D.v * (D.w * D.y)
  rw [← mul_assoc, mul_comm _ D.v, mul_comm D.y D.w]⟩

end GapImagesOfCommutativeAssociationMonoid.Proofs
