import GapImagesOfSmithCoordinates.Article

namespace GapImagesOfSmithCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  change D.e.repr _ _ = _
  rw [D.h D.i]
  simp⟩

end GapImagesOfSmithCoordinates.Proofs
