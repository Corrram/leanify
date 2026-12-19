import GapImagesOfUnitLift.Article

namespace GapImagesOfUnitLift.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  apply Units.ext
  rfl⟩

end GapImagesOfUnitLift.Proofs
