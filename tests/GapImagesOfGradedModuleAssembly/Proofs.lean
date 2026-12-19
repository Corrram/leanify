import GapImagesOfGradedModuleAssembly.Article

namespace GapImagesOfGradedModuleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.l D.y D.w D.v⟩

end GapImagesOfGradedModuleAssembly.Proofs
