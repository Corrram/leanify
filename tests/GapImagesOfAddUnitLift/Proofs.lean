import GapImagesOfAddUnitLift.Article

namespace GapImagesOfAddUnitLift.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  apply AddUnits.ext
  rfl⟩

end GapImagesOfAddUnitLift.Proofs
