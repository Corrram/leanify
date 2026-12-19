import GapImagesOfModuleActionConstruction.Article

namespace GapImagesOfModuleActionConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.m
  let _ : DistribMulAction D.R D.A := DistribMulAction.mk D.h D.k
  let _ : Module D.R D.A := Module.mk D.l D.i
  change (D.c + D.d) • (D.y + D.z) = (D.c • D.y + D.c • D.z) + (D.d • D.y + D.d • D.z)
  rw [add_smul, smul_add, smul_add]⟩

end GapImagesOfModuleActionConstruction.Proofs
