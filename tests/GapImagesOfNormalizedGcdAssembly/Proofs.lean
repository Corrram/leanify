import GapImagesOfNormalizedGcdAssembly.Article

namespace GapImagesOfNormalizedGcdAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.p D.y D.w⟩

end GapImagesOfNormalizedGcdAssembly.Proofs
