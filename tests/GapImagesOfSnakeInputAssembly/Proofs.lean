import GapImagesOfSnakeInputAssembly.Article

namespace GapImagesOfSnakeInputAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.z,D.t⟩⟩

end GapImagesOfSnakeInputAssembly.Proofs
