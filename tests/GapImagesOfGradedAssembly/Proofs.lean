import GapImagesOfGradedAssembly.Article

namespace GapImagesOfGradedAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.y.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  rfl⟩

end GapImagesOfGradedAssembly.Proofs
