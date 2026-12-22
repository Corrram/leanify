import GapImagesOfSubfieldObjects.Article

namespace GapImagesOfSubfieldObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  exact Subfield.map_le_iff_le_comap⟩

end GapImagesOfSubfieldObjects.Proofs
