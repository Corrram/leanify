import GapImagesOfLeftResolutionAssembly.Article

namespace GapImagesOfLeftResolutionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.X⟩

end GapImagesOfLeftResolutionAssembly.Proofs
