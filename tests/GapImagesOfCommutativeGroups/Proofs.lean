import GapImagesOfCommutativeGroups.Article

namespace GapImagesOfCommutativeGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ : Group D.A := Group.mk D.i
  let _ : CommGroup D.A := CommGroup.mk D.c
  change D.y * D.z * D.y⁻¹ = D.z
  rw [mul_comm D.y D.z, mul_assoc, mul_inv_cancel, mul_one]⟩

end GapImagesOfCommutativeGroups.Proofs
