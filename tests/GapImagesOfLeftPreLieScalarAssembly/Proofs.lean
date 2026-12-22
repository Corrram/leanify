import GapImagesOfLeftPreLieScalarAssembly.Article

namespace GapImagesOfLeftPreLieScalarAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.m
  let _ := D.t
  let _ := D.u
  let _ : LeftPreLieRing D.A := LeftPreLieRing.mk D.h
  let _ : LeftPreLieAlgebra D.R D.A := LeftPreLieAlgebra.mk
  change ⁅D.c • D.y,D.z⁆ = D.c • ⁅D.y,D.z⁆
  exact smul_lie _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.m
  let _ := D.t
  let _ := D.u
  let _ : LeftPreLieRing D.A := LeftPreLieRing.mk D.h
  let _ : LeftPreLieAlgebra D.R D.A := LeftPreLieAlgebra.mk
  change ⁅D.y,⁅D.z,D.w⁆⁆ = ⁅⁅D.y,D.z⁆,D.w⁆ + ⁅D.z,⁅D.y,D.w⁆⁆
  exact leibniz_lie _ _ _⟩

end GapImagesOfLeftPreLieScalarAssembly.Proofs
