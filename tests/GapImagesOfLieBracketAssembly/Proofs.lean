import GapImagesOfLieBracketAssembly.Article

namespace GapImagesOfLieBracketAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.m
  let _ := D.b
  let _ : LieRing D.A := LieRing.mk D.h D.k D.s D.j
  let _ : LieAlgebra D.R D.A := LieAlgebra.mk D.t
  change ⁅D.c • D.y,D.z⁆ = D.c • ⁅D.y,D.z⁆
  exact smul_lie _ _ _⟩

end GapImagesOfLieBracketAssembly.Proofs
