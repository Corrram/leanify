import GapImagesOfDistributiveExpansion.Article

namespace GapImagesOfDistributiveExpansion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.m
  let _ : Distrib D.A := Distrib.mk D.h D.k
  change (D.y + D.z) * (D.w + D.v) = (D.y * D.w + D.y * D.v) + (D.z * D.w + D.z * D.v)
  rw [add_mul, mul_add, mul_add]⟩

end GapImagesOfDistributiveExpansion.Proofs
