import GapImagesOfLieIdealObjects.Article

namespace GapImagesOfLieIdealObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.b
  let _ := D.u
  let _ := D.v
  exact LieIdeal.map_le_iff_le_comap⟩

end GapImagesOfLieIdealObjects.Proofs
