import GapImagesOfValuativeRelationAssembly.Article

namespace GapImagesOfValuativeRelationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.s
  exact D.h.le_iff_le⟩

end GapImagesOfValuativeRelationAssembly.Proofs
