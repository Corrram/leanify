import GapImagesOfQuadraticCategoryAssembly.Article

namespace GapImagesOfQuadraticCategoryAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact D.f.map_app D.y⟩

end GapImagesOfQuadraticCategoryAssembly.Proofs
