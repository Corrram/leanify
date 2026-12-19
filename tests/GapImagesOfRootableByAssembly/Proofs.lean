import GapImagesOfRootableByAssembly.Article

namespace GapImagesOfRootableByAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.q D.y D.ht⟩

end GapImagesOfRootableByAssembly.Proofs
