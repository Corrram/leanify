import GapImagesOfLieModuleAssembly.Article

namespace GapImagesOfLieModuleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.l
  let _ := D.a
  let _ := D.b
  let _ : LieRingModule D.L D.A := LieRingModule.mk D.h D.k D.j
  change ⁅⁅D.y,D.z⁆,D.w⁆ = ⁅D.y,⁅D.z,D.w⁆⁆ - ⁅D.z,⁅D.y,D.w⁆⁆
  exact eq_sub_iff_add_eq.mpr (D.j D.y D.z D.w).symm⟩

end GapImagesOfLieModuleAssembly.Proofs
