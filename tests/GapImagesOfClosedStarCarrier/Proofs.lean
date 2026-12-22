import GapImagesOfClosedStarCarrier.Article

namespace GapImagesOfClosedStarCarrier.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.y.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  let _ := D.sr
  let _ := D.sa
  let _ := D.t
  intro c
  exact D.S.smul_mem (D.h D.y.property) c⟩

end GapImagesOfClosedStarCarrier.Proofs
