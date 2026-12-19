import GapImagesOfSubsemiringObjects.Article

namespace GapImagesOfSubsemiringObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  exact Subsemiring.map_le_iff_le_comap⟩

end GapImagesOfSubsemiringObjects.Proofs
