import GapImagesOfOreAssembly.Article

namespace GapImagesOfOreAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.e D.y D.t⟩

end GapImagesOfOreAssembly.Proofs
