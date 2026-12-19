import GapImagesOfEquidecompositionAssembly.Article

namespace GapImagesOfEquidecompositionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.e.left_inv D.t⟩

end GapImagesOfEquidecompositionAssembly.Proofs
