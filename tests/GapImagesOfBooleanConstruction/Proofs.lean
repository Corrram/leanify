import GapImagesOfBooleanConstruction.Article

namespace GapImagesOfBooleanConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ : BooleanRing D.A := BooleanRing.mk D.h
  change D.y * D.z = D.z * D.y
  exact mul_comm _ _⟩

end GapImagesOfBooleanConstruction.Proofs
