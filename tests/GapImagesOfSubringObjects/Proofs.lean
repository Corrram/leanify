import GapImagesOfSubringObjects.Article

namespace GapImagesOfSubringObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  exact Subring.map_le_iff_le_comap⟩

end GapImagesOfSubringObjects.Proofs
