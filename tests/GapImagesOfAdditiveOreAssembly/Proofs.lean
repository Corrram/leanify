import GapImagesOfAdditiveOreAssembly.Article

namespace GapImagesOfAdditiveOreAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.e D.y D.t⟩

end GapImagesOfAdditiveOreAssembly.Proofs
