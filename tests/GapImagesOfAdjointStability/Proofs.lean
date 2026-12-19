import GapImagesOfAdjointStability.Article

namespace GapImagesOfAdjointStability.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.z.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.l
  let _ := D.u
  intro a
  exact D.h D.y.property⟩

end GapImagesOfAdjointStability.Proofs
