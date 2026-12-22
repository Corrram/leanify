import GapImagesOfIntermediateFieldObjects.Article

namespace GapImagesOfIntermediateFieldObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.b
  let _ := D.u
  let _ := D.v
  exact IntermediateField.map_le_iff_le_comap⟩

end GapImagesOfIntermediateFieldObjects.Proofs
