import GapImagesOfAdditiveRearrangement.Article

namespace GapImagesOfAdditiveRearrangement.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ : AddSemigroup D.A := AddSemigroup.mk D.h
  let _ : AddCommSemigroup D.A := AddCommSemigroup.mk D.c
  change D.y + (D.z + D.w) = D.z + (D.y + D.w)
  exact add_left_comm _ _ _⟩

end GapImagesOfAdditiveRearrangement.Proofs
