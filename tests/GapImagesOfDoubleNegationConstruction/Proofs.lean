import GapImagesOfDoubleNegationConstruction.Article

namespace GapImagesOfDoubleNegationConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.n
  let _ : InvolutiveNeg D.A := InvolutiveNeg.mk D.h
  let _ : HasDistribNeg D.A := HasDistribNeg.mk D.l D.r
  change -D.y * -D.z = D.y * D.z
  rw [neg_mul, mul_neg, neg_neg]⟩

end GapImagesOfDoubleNegationConstruction.Proofs
