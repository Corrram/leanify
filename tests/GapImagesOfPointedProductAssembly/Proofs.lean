import GapImagesOfPointedProductAssembly.Article

namespace GapImagesOfPointedProductAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.h D.y,D.k D.y⟩⟩

end GapImagesOfPointedProductAssembly.Proofs
