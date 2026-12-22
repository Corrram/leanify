import GapImagesOfAddSubgroupObjects.Article

namespace GapImagesOfAddSubgroupObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  exact AddSubgroup.map_le_iff_le_comap⟩

end GapImagesOfAddSubgroupObjects.Proofs
