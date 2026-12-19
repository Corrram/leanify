import GapImagesOfPresheafDerivAssembly.Article

namespace GapImagesOfPresheafDerivAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.a D.b⟩

end GapImagesOfPresheafDerivAssembly.Proofs
