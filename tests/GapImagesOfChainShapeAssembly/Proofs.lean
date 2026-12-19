import GapImagesOfChainShapeAssembly.Article

namespace GapImagesOfChainShapeAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.m D.t⟩

end GapImagesOfChainShapeAssembly.Proofs
