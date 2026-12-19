import GapImagesOfNeighborOrderAssembly.Article

namespace GapImagesOfNeighborOrderAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.k D.y, D.h D.y⟩⟩

end GapImagesOfNeighborOrderAssembly.Proofs
