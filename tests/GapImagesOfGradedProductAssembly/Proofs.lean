import GapImagesOfGradedProductAssembly.Article

namespace GapImagesOfGradedProductAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.l D.a D.b D.c⟩

end GapImagesOfGradedProductAssembly.Proofs
