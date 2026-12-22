import GapImagesOfStarWithoutUnit.Article

namespace GapImagesOfStarWithoutUnit.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  let _ := D.s
  exact (D.k _).trans (congrArg Star.star (D.h D.y D.z))⟩

end GapImagesOfStarWithoutUnit.Proofs
