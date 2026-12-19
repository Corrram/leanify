import GapImagesOfAlgebraActionConstruction.Article

namespace GapImagesOfAlgebraActionConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.m
  let _ : Algebra D.R D.A := Algebra.mk D.f D.h D.k
  change (D.c • D.y) * D.z = D.y * (D.c • D.z)
  rw [smul_mul_assoc, mul_smul_comm]⟩

end GapImagesOfAlgebraActionConstruction.Proofs
