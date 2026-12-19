import GapImagesOfGradedUnitAssembly.Article

namespace GapImagesOfGradedUnitAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.y⟩

end GapImagesOfGradedUnitAssembly.Proofs
