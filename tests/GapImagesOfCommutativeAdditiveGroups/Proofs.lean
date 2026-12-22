import GapImagesOfCommutativeAdditiveGroups.Article

namespace GapImagesOfCommutativeAdditiveGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ : AddGroup D.A := AddGroup.mk D.i
  let _ : AddCommGroup D.A := AddCommGroup.mk D.c
  change D.y + D.z + -D.y = D.z
  rw [add_comm D.y D.z, add_assoc, add_neg_cancel, add_zero]⟩

end GapImagesOfCommutativeAdditiveGroups.Proofs
