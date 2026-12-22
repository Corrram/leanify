import GapImagesOfKleeneAssembly.Article

namespace GapImagesOfKleeneAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.y D.z D.t⟩

end GapImagesOfKleeneAssembly.Proofs
